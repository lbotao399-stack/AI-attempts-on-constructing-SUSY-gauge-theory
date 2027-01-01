import ActualSelectedCalibration432
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Construct the selected two-current row and its actual transported
finite matrix. Entry convergence and product identities use only the
same counted subsequence already used for all physical observations. -/
namespace ChargeCalibration
open Filter Topology Matrix
open scoped BigOperators
noncomputable section

def planeMatrix (B : Transfer) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun r t => B (EuclideanSpace.single t 1) r

def planeMap (M : Matrix (Fin 2) (Fin 2) ℂ) : Transfer :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap.comp
    (M.mulVecLin.toContinuousLinearMap.comp (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap)

theorem planeMap_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (z : Plane) (r : Fin 2) :
    planeMap M z r = ∑ t, M r t * z t := rfl

theorem plane_basis_sum (z : Plane) :
    ∑ t : Fin 2, (z t) • EuclideanSpace.single t 1 = z := by
  ext r
  change (EuclideanSpace.proj (𝕜:=ℂ) r)
    (∑ t : Fin 2, (z t) • EuclideanSpace.single t 1) = z r
  rw [map_sum]
  simp [EuclideanSpace.single_apply,smul_eq_mul]

theorem planeMap_matrix (B : Transfer) : planeMap (planeMatrix B) = B := by
  ext z r
  calc
    planeMap (planeMatrix B) z r = ∑ t, B (EuclideanSpace.single t 1) r * z t := by
      rw [planeMap_apply]
      rfl
    _ = (EuclideanSpace.proj (𝕜:=ℂ) r) (B (∑ t : Fin 2, z t • EuclideanSpace.single t 1)) := by
      rw [map_sum,map_sum]
      simp only [map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = B z r := by rw [plane_basis_sum]; rfl

theorem planeMatrix_map (M : Matrix (Fin 2) (Fin 2) ℂ) :
    planeMatrix (planeMap M) = M := by
  ext r t
  simp [planeMatrix,planeMap_apply,EuclideanSpace.single_apply]

def planeMapLinear : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Transfer where
  toFun := planeMap
  map_add' := by intro M N; ext z r; simp [planeMap_apply,add_mul,Finset.sum_add_distrib]
  map_smul' := by intro c M; ext z r; simp [planeMap_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem planeMap_continuous : Continuous planeMap := planeMapLinear.continuous_of_finiteDimensional

theorem plane_coeff_limit {z : ℕ → Plane} {z₀ : Plane}
    (H : ∀ r, Tendsto (fun j => z j r) atTop (𝓝 (z₀ r))) :
    Tendsto z atTop (𝓝 z₀) := by
  have h : Tendsto (fun j => (EuclideanSpace.equiv (Fin 2) ℂ) (z j))
      atTop (𝓝 ((EuclideanSpace.equiv (Fin 2) ℂ) z₀)) := tendsto_pi_nhds.mpr H
  simpa only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using
    ((EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.tendsto _).comp h

theorem plane_matrix_limit {B : ℕ → Transfer} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (H : ∀ r t, Tendsto (fun j => planeMatrix (B j) r t) atTop (𝓝 (M r t))) :
    Tendsto B atTop (𝓝 (planeMap M)) := by
  have hm : Tendsto (fun j => planeMatrix (B j)) atTop (𝓝 M) :=
    tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr (H r)
  simpa only [Function.comp_apply,planeMap_matrix] using
    ((planeMap_continuous.tendsto M).comp hm)

theorem plane_transport_limit {B : ℕ → Transfer} {z y : ℕ → Plane}
    {M : Matrix (Fin 2) (Fin 2) ℂ} {z₀ y₀ : Plane} (L : ℝ)
    (hB : ∀ r t, Tendsto (fun j => planeMatrix (B j) r t) atTop (𝓝 (M r t)))
    (hz : ∀ r, Tendsto (fun j => z j r) atTop (𝓝 (z₀ r)))
    (hy : ∀ r, Tendsto (fun j => y j r) atTop (𝓝 (y₀ r)))
    (h : ∀ j, z j = Real.sqrt L • B j (y j)) :
    z₀ = Real.sqrt L • planeMap M y₀ := by
  ext r
  have hrow : Tendsto (fun j => ((Real.sqrt L:ℝ):ℂ) *
      ∑ t, planeMatrix (B j) r t * y j t) atTop
      (𝓝 (((Real.sqrt L:ℝ):ℂ) * ∑ t, M r t * y₀ t)) :=
    tendsto_const_nhds.mul (tendsto_finset_sum _ fun t _ => (hB r t).mul (hy t))
  have he : (fun j => ((Real.sqrt L:ℝ):ℂ) *
      ∑ t, planeMatrix (B j) r t * y j t) = fun j => z j r := by
    funext j
    rw [h j,← planeMap_matrix (B j),PiLp.smul_apply,Complex.real_smul,planeMap_apply]
  rw [he] at hrow
  rw [PiLp.smul_apply,Complex.real_smul,planeMap_apply]
  exact tendsto_nhds_unique (hz r) hrow

/-- Unit initial row and the exact transported identity ensure every
selected coefficient is nonzero. No uniform bound on the limit
direction after re-normalization is needed here. -/
theorem selected_coeff_nonzero (z : ℕ → Plane) (M : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (L : ℝ) (hu : ‖z 0‖=1)
    (ht : ∀ q, z q = Real.sqrt L • planeMap (M q) (z (q+1))) :
    ∀ q, z q ≠ 0 := by
  intro q
  induction q with
  | zero =>
    intro h
    rw [h,norm_zero] at hu
    norm_num at hu
  | succ q ih =>
    intro h
    apply ih
    rw [ht q,h,map_zero,smul_zero]

/-- Actual fixed common costs chosen before the history. The finite
bounds pass to the selected chain by ordinary norm continuity. -/
def selectedChain (k : Costs) (z : ℕ → Plane) (M : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (r h S : ℕ → ℝ)
    (hz : ∀ q,z q ≠ 0) (hr : ∀ q,0<r q) (hh : ∀ q,0<h q) (hs : ∀ q,0<S q)
    (spacing : ∀ q,r q=k.L*r (q+1))
    (transport : ∀ q,z q=Real.sqrt k.L • planeMap (M q) (z (q+1)))
    (start : k.initial ≤ ‖z 0‖^2/r 0)
    (early : ∀ q<k.J,‖planeMap (M q)‖^2≤k.U)
    (late : ∀ q≥k.J,‖planeMap (M q)-ContinuousLinearMap.id ℂ Plane‖≤Real.sqrt k.loss-1)
    (spin : ∀ q,(S q)^2*(h q)^2≤k.spin*k.loss^q) : Chain k where
  frame q := frameOfColumn (z q) (hz q) (r q) (h q) (S q) (hr q) (hh q) (hs q)
  dir q := directionOfColumn (z q) (hz q)
  step q := planeMap (M q)
  spacing := spacing
  transport := by
    intro q
    rw [columnOfDirection,columnOfDirection]
    exact transport q
  start := start
  early := early
  late := late
  spin := spin

end
end ChargeCalibration

#print axioms ChargeCalibration.planeMap_matrix
#print axioms ChargeCalibration.plane_matrix_limit
#print axioms ChargeCalibration.plane_transport_limit
#print axioms ChargeCalibration.selected_coeff_nonzero

namespace ChargeCalibration
open Filter Topology LatticeGap
open scoped BigOperators
noncomputable section

/-- Uniform original source costs chosen at cell level, before a
particular history is presented. Positive per-q floors of h and S
are the original finite-level normalization bounds. -/
structure SelectedCurrentCosts {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    (k : Costs) (A : ActualSelectionInput tr i c k.L s base C mass) : Prop where
  initial : k.initial ≤ 1/(tr.a 0)
  early : ∀ j q, q<k.J → ‖(A.physical.B j q).toContinuousLinearMap‖^2 ≤ k.U
  late : ∀ j q, k.J≤q →
    ‖(A.physical.B j q).toContinuousLinearMap-ContinuousLinearMap.id ℂ Plane‖ ≤
      Real.sqrt k.loss-1
  spin : ∀ j q, (A.physical.curvature j q)^2*(A.physical.spin j q)^2 ≤ k.spin*k.loss^q
  spin_floor : ∀ q, ∃ d > 0, ∀ j, d ≤ A.physical.spin j q
  curv_floor : ∀ q, ∃ d > 0, ∀ j, d ≤ A.physical.curvature j q

def currentKey {m : ℕ} (q : ℕ) (r : Fin 2) : SelectedCoordinate m :=
  .inr (.inr (.inl (q,r)))
def transportKey {m : ℕ} (q : ℕ) (r t : Fin 2) : SelectedCoordinate m :=
  .inr (.inr (.inr (.inl (q,0,r,t))))
def normalizerKey {m : ℕ} (q : ℕ) (which : Fin 2) : SelectedCoordinate m :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl (q,which)))))))

def selectedCoeff {m : ℕ} (b : SelectedCoordinate m → ℂ) (q : ℕ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm (fun r => b (currentKey q r))

def selectedTransportMatrix {m : ℕ} (b : SelectedCoordinate m → ℂ) (q : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun r t => b (transportKey q r t)

def selectedSpin {m : ℕ} (b : SelectedCoordinate m → ℂ) (q : ℕ) : ℝ :=
  (b (normalizerKey q 0)).re

def selectedCurv {m : ℕ} (b : SelectedCoordinate m → ℂ) (q : ℕ) : ℝ :=
  (b (normalizerKey q 1)).re

/-- The selected coefficients, matrix and normalizers are all
limits of the original finite rows on the same refinement. -/
structure SelectedCurrentConvergence {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    {k : Costs} (A : ActualSelectionInput tr i c k.L s base C mass)
    (b : SelectedCoordinate mass.n → ℂ) (j : ℕ → ℕ) : Prop where
  coeff : ∀ q, Tendsto (fun n => A.physical.coeff (j n) q) atTop (𝓝 (selectedCoeff b q))
  matrix : ∀ q r t, Tendsto (fun n => planeMatrix
    (A.physical.B (j n) q).toContinuousLinearMap r t) atTop
      (𝓝 (selectedTransportMatrix b q r t))
  transport : ∀ q, Tendsto (fun n => (A.physical.B (j n) q).toContinuousLinearMap)
    atTop (𝓝 (planeMap (selectedTransportMatrix b q)))
  spin : ∀ q, Tendsto (fun n => A.physical.spin (j n) q) atTop (𝓝 (selectedSpin b q))
  curv : ∀ q, Tendsto (fun n => A.physical.curvature (j n) q) atTop (𝓝 (selectedCurv b q))

theorem selectedCurrentConvergence {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    {k : Costs} (A : ActualSelectionInput tr i c k.L s base C mass)
    (b : SelectedCoordinate mass.n → ℂ) (j : ℕ → ℕ)
    (B : ∀ t, Tendsto (fun n => A.coordinate (j n) t) atTop (𝓝 (b t))) :
    SelectedCurrentConvergence A b j := by
  have hm (q : ℕ) (r t : Fin 2) : Tendsto
      (fun n => planeMatrix (A.physical.B (j n) q).toContinuousLinearMap r t)
      atTop (𝓝 (selectedTransportMatrix b q r t)) := by
    simpa [planeMatrix,selectedTransportMatrix,transportKey,ActualSelectionInput.coordinate] using
      B (transportKey q r t)
  refine ⟨?_,hm,fun q => plane_matrix_limit (hm q),?_,?_⟩
  · intro q
    apply plane_coeff_limit
    intro r
    simpa [selectedCoeff,currentKey,ActualSelectionInput.coordinate] using
      B (currentKey q r)
  · intro q
    have h : Tendsto (fun n => (A.physical.spin (j n) q:ℂ))
        atTop (𝓝 (b (normalizerKey q 0))) := by
      simpa [normalizerKey,ActualSelectionInput.coordinate] using B (normalizerKey q 0)
    simpa [selectedSpin,Function.comp_apply] using
      ((Complex.continuous_re.tendsto _).comp h)
  · intro q
    have h : Tendsto (fun n => (A.physical.curvature (j n) q:ℂ))
        atTop (𝓝 (b (normalizerKey q 1))) := by
      simpa [normalizerKey,ActualSelectionInput.coordinate] using B (normalizerKey q 1)
    simpa [selectedCurv,Function.comp_apply] using
      ((Complex.continuous_re.tendsto _).comp h)

theorem selected_current_unit {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    {k : Costs} {A : ActualSelectionInput tr i c k.L s base C mass}
    {b : SelectedCoordinate mass.n → ℂ} {j : ℕ → ℕ}
    (B : SelectedCurrentConvergence A b j) :
    ‖selectedCoeff b 0‖=1 := by
  have h := (B.coeff 0).norm
  simp only [ActualRestrictedCurrent.coeff,A.physical.unit] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem selected_current_transport {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    {k : Costs} {A : ActualSelectionInput tr i c k.L s base C mass}
    {b : SelectedCoordinate mass.n → ℂ} {j : ℕ → ℕ}
    (B : SelectedCurrentConvergence A b j) (q : ℕ) :
    selectedCoeff b q = Real.sqrt k.L • planeMap (selectedTransportMatrix b q) (selectedCoeff b (q+1)) := by
  apply plane_transport_limit _ (B.matrix q)
  · intro r
    exact ((EuclideanSpace.proj (𝕜:=ℂ) r).continuous.tendsto _).comp (B.coeff q)
  · intro r
    exact ((EuclideanSpace.proj (𝕜:=ℂ) r).continuous.tendsto _).comp (B.coeff (q+1))
  · intro n
    exact A.physical.coeff_transport (ratio_pos k) (j n) q

/-- Build the complete selected chain under the fixed original
uniform costs. This includes actual positive frame multipliers,
derived rather than independently supplied after selection. -/
def selectedActualChain {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    {k : Costs} {A : ActualSelectionInput tr i c k.L s base C mass}
    {b : SelectedCoordinate mass.n → ℂ} {j : ℕ → ℕ}
    (H : SelectedCurrentCosts k A) (B : SelectedCurrentConvergence A b j) : Chain k :=
  selectedChain k (selectedCoeff b) (selectedTransportMatrix b) tr.a
    (selectedSpin b) (selectedCurv b)
    (selected_coeff_nonzero _ _ _ (selected_current_unit B) (selected_current_transport B))
    tr.a_pos
    (by
      intro q
      obtain ⟨d,hd,h⟩ := H.spin_floor q
      exact hd.trans_le (le_of_tendsto (B.spin q) (Eventually.of_forall fun n => h (j n))))
    (by
      intro q
      obtain ⟨d,hd,h⟩ := H.curv_floor q
      exact hd.trans_le (le_of_tendsto (B.curv q) (Eventually.of_forall fun n => h (j n))))
    (by intro q; simpa [A.same_mesh] using A.physical.spacing 0 q)
    (selected_current_transport B)
    (by rw [selected_current_unit B,one_pow]; exact H.initial)
    (by
      intro q hq
      exact le_of_tendsto ((B.transport q).norm.pow 2)
        (Eventually.of_forall fun n => H.early (j n) q hq))
    (by
      intro q hq
      exact le_of_tendsto ((B.transport q).sub tendsto_const_nhds).norm
        (Eventually.of_forall fun n => H.late (j n) q hq))
    (by
      intro q
      exact le_of_tendsto (((B.curv q).pow 2).mul ((B.spin q).pow 2))
        (Eventually.of_forall fun n => H.spin (j n) q))

end
end ChargeCalibration

#print axioms ChargeCalibration.selectedCurrentConvergence
#print axioms ChargeCalibration.selected_current_transport
#print axioms ChargeCalibration.selectedActualChain

namespace ChargeCalibration
open Filter Topology LatticeGap
noncomputable section

/-- Restrict the exact finite physical current family to the same
subsequence selected for the actual bare words and scalar rows. -/
def reindexRestricted {L a0 : ℝ} (A : ActualRestrictedCurrent ℕ L a0) (j : ℕ → ℕ) :
    ActualRestrictedCurrent ℕ L a0 where
  full n := A.full (j n)
  B n q := A.B (j n) q
  u n := A.u (j n)
  unit n := A.unit (j n)
  mesh n q := A.mesh (j n) q
  spin n q := A.spin (j n) q
  curvature n q := A.curvature (j n) q
  mesh_zero n := A.mesh_zero (j n)
  mesh_pos n q := A.mesh_pos (j n) q
  spin_pos n q := A.spin_pos (j n) q
  curvature_pos n q := A.curvature_pos (j n) q
  spacing n q := A.spacing (j n) q
  intertwine n q μ α z := A.intertwine (j n) q μ α z
  fixed_step_bound q := by
    obtain ⟨C,hC,h⟩ := A.fixed_step_bound q
    exact ⟨C,hC,fun n => h (j n)⟩
  late_uniform ε hε := by
    obtain ⟨J,h⟩ := A.late_uniform ε hε
    exact ⟨J,fun n q hq => h (j n) q hq⟩
  spin_uniform ν hν := by
    obtain ⟨C,hC,h⟩ := A.spin_uniform ν hν
    exact ⟨C,hC,fun n q => h (j n) q⟩

theorem reindexRestricted_coeff {L a0 : ℝ} (A : ActualRestrictedCurrent ℕ L a0)
    (j : ℕ → ℕ) (n q : ℕ) :
    (reindexRestricted A j).coeff n q = A.coeff (j n) q := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [ActualRestrictedCurrent.coeff,reindexRestricted,ih]

/-- Final actual chain binding: the current used in WardResiduals
is precisely the same original finite family on this subsequence.
All selected frame data are its limits. -/
def selectedCurrentBinding {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ}
    {s : ℕ} {base : ActualFreeCalibration} {C : ℝ} {mass : ActualMassTemplate C}
    {k : Costs} {A : ActualSelectionInput tr i c k.L s base C mass}
    {b : SelectedCoordinate mass.n → ℂ} {j : ℕ → ℕ}
    (H : SelectedCurrentCosts k A) (B : SelectedCurrentConvergence A b j) :
    ActualCurrentBinding tr (c ∘ j) A.columns k (selectedActualChain H B) where
  physical := reindexRestricted A.physical j
  same_columns := fun n => A.same_columns (j n)
  same_mesh := fun n q => A.same_mesh (j n) q
  frame_mesh := fun q => rfl
  coeff_limit := by
    intro q
    have he : column ((selectedActualChain H B).frame q) ((selectedActualChain H B).dir q) =
        selectedCoeff b q := by
      unfold selectedActualChain selectedChain
      exact columnOfDirection _ _ _ _ _ _ _ _
    rw [he]
    simpa only [reindexRestricted_coeff] using B.coeff q
  step_limit := fun q => B.transport q
  spin_limit := fun q => B.spin q
  curvature_limit := fun q => B.curv q

end
end ChargeCalibration

#print axioms ChargeCalibration.reindexRestricted_coeff
#print axioms ChargeCalibration.selectedCurrentBinding
