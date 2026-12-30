import Support

/-! Integrability of fixed ordered rows at fixed finite side and mass.
The sign series is controlled only on the closed gauge support. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.Fock
open Actual1655.Physical Majorana1655 MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.Transport
variable {N : Side} {v : ℕ}

theorem shift_continuous (N : Side) (i : Axis) :
    Continuous (fun U : Bkg N => (physicalFrame U).T i) := by
  apply (jump_cont (advance i)).comp
  refine continuous_pi fun x => ?_
  change Continuous (fun U : Bkg N => seam (seams N) x i • color matter (U (x,i)))
  have hc : Continuous (fun U : Bkg N => color matter (U (x,i))) := by
    refine continuous_matrix ?_
    intro a b
    exact (continuous_const (y := (1 : Op SpinIdx) a.1 b.1)).mul
      ((matter_cont.comp (continuous_apply (x,i))).matrix_elem a.2 b.2)
  exact (continuous_const (y := seam (seams N) x i)).smul hc

theorem kernel_continuous (N : Side) : Continuous (fun U : Bkg N => (physicalFrame U).H) := by
  simp only [WilsonFrame.H,WilsonFrame.H0,WilsonFrame.inc,WilsonFrame.lap,WilsonFrame.diff]
  refine continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun i _ => ?_))
  have c := shift_continuous N i
  exact (continuous_const.sub ((continuous_const (y := (1/2 : ℝ))).smul (c.add c.star))).add
    (continuous_const.mul ((continuous_const (y := (1/2 : ℝ))).smul (c.sub c.star)))

theorem overlap_on (s : Set (Bkg N)) (safe : ∀ U ∈ s, Safe (physicalFrame U).H) :
    ContinuousOn (fun U : Bkg N => (physicalFrame U).overlap) s := by
  have hc := (kernel_continuous N).continuousOn (s := s)
  have hr := (continuousOn_rsEval (n := Model N) rho_lt rho_pos.le).comp hc
    (show Set.MapsTo _ s _ from fun U h => (safe U h).good)
  have pol := ((continuousOn_const (c := (1/16 : ℝ))).smul hc).mul hr
  have ch := (continuousOn_const (c := spin N Slot grading)).mul pol
  exact (continuousOn_const (c := (1/2 : ℝ))).smul
    ((continuousOn_const (c := (1 : Op (Model N)))).add ch)

theorem mass_on (s : Set (Bkg N)) (safe : ∀ U ∈ s, Safe (physicalFrame U).H)
    (e : Site N ≃ Fin v) (m : ℂ) :
    ContinuousOn (fun U : Bkg N => massMatrix e U m) s := by
  have pp : Continuous (pull e) := by
    refine continuous_matrix fun i j => ?_
    exact continuous_id.matrix_elem (index e i) (index e j)
  have kin := (continuousOn_const (c := m • (1 : Op (Model N)))).add
    ((continuousOn_const (c := 1-m)).smul (overlap_on s safe))
  exact pp.comp_continuousOn ((continuousOn_const (c := actualCharge (1 : Bkg N))).mul kin)

theorem inserted_cont {J : Type} [LinearOrder J] [Fintype J] (left : Bool)
    (rows : List (J → ℂ)) : Continuous (fun A : Op J => inserted left A rows) := by
  induction rows with
  | nil => exact pairWave_cont
  | cons r rows ih =>
    simp only [inserted]
    have h := (acts (create (WithLp.toLp 2 r))).continuous.comp ih
    cases (left && (rows.length % 2 == 1))
    · exact h
    · exact h.neg

def value (A : Bkg N → Op (Slots v)) (e : Site N ≃ Fin v) (left : Bool)
    (rows : List (Model N → ℂ)) (U : Bkg N) : ℂ :=
  (inserted left (A U) (pullRows e rows)).ofLp Finset.univ

theorem top_on (s : Set (Bkg N)) (safe : ∀ U ∈ s, Safe (physicalFrame U).H)
    (e : Site N ≃ Fin v) (m : ℂ) (left : Bool) (rows : List (Model N → ℂ)) :
    ContinuousOn (value (fun U => massMatrix e U m) e left rows) s :=
  (PiLp.continuous_apply _ _ Finset.univ).comp_continuousOn
    ((inserted_cont left (pullRows e rows)).comp_continuousOn (mass_on s safe e m))

def weighted (β : ℝ) (b : Site N → Axis → Axis → Bool) (f : Bkg N → ℂ) (U : Bkg N) : ℂ :=
  (gaugeDensity β b U : ℂ) * f U

theorem weighted_integrable (β : ℝ) (b : Site N → Axis → Axis → Bool)
    (f : Bkg N → ℂ) (cont : ContinuousOn f (tsupport (gaugeDensity β b))) :
    Integrable (weighted β b f) (linkHaar N) := by
  have subset : Function.support (weighted β b f) ⊆ tsupport (gaugeDensity β b) := by
    intro U h
    apply subset_closure
    apply Function.mem_support.mpr
    intro hz
    exact (Function.mem_support.mp h) (by simp [weighted,hz])
  unfold linkHaar
  apply (integrableOn_iff_integrable_of_support_subset subset).mp
  have cc : ContinuousOn (weighted β b f) (tsupport (gaugeDensity β b)) :=
    (Complex.continuous_ofReal.comp (gaugeDensity_cont β b)).continuousOn.mul cont
  exact cc.integrableOn_compact (isClosed_tsupport _).isCompact

#print axioms shift_continuous
/-- Same background, same face lift, same density. The two integrable
functions coincide even off the support because the weight vanishes. -/
theorem weighted_law (β : ℝ) (b : Site N → Axis → Axis → Bool)
    (sym : SymmetricFaces b) (e : Site N ≃ Fin v) (m : ℂ)
    (left : Bool) (rows : List (Model N → ℂ)) :
    weighted β b (value (fun U => realMass e axes U m) e left rows) =
    weighted β b (value (fun U => massMatrix e U m) e left (rows.map (portRow axes))) := by
  funext U
  by_cases h : gaugeDensity β b U = 0
  · simp [weighted,h]
  have hs : U ∈ tsupport (gaugeDensity β b) := subset_closure (Function.mem_support.mpr h)
  exact congrArg (fun z : ℂ => (gaugeDensity β b U : ℂ) * z)
    (axes_top e U (support_cap β b sym U hs) m left rows)

theorem integral_law (β : ℝ) (b : Site N → Axis → Axis → Bool)
    (sym : SymmetricFaces b) (e : Site N ≃ Fin v) (m : ℂ)
    (left : Bool) (rows : List (Model N → ℂ)) :
    let f := weighted β b (value (fun U => realMass e axes U m) e left rows)
    let g := weighted β b (value (fun U => massMatrix e U m) e left (rows.map (portRow axes)))
    Integrable f (linkHaar N) ∧ Integrable g (linkHaar N) ∧
      (∫ U, f U ∂linkHaar N) = ∫ U, g U ∂linkHaar N := by
  dsimp only
  rw [weighted_law β b sym e m left rows]
  have hi := weighted_integrable β b _ (top_on _
    (fun U h => (support_safe β b sym U h).2.1) e m left (rows.map (portRow axes)))
  exact ⟨hi,hi,rfl⟩

#print axioms kernel_continuous
#print axioms overlap_on
#print axioms mass_on
#print axioms inserted_cont
#print axioms top_on
#print axioms weighted_integrable
#print axioms weighted_law
#print axioms integral_law
end Actual1655.Transport
