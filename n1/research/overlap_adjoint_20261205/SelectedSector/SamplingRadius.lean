import SelectedSector.Sampling

/-! Continue the sampled curve by a constant at the large-distance
end. Every one of the finitely many samples stays separated, and
the curve equals the literal linear reading on a common tail. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {B₀ : TensorBasis V}
    {d q k : ℕ} {W : TensorWindow B₀ q}
attribute [local instance] sphere_compact angularHilbert_finite
variable {I : Type} {p : Separated I V} {out : Fin k → V}
    {M : Submodule ℂ (NativeCanonicalCoordinates d q k)}
    {L : SiteData I V}

variable (a : Interpolation (response p out M)) (L : SiteData I V)

theorem sampling_radius :
    ∃ b : ℝ, ∀ t ≥ b, ∀ j, ∀ ω : UnitSphere₃,
      separatedAt (L.radius (a.pick j).1) (relativeSite t ω.val) := by
  apply eventually_atTop.1
  exact eventually_all.mpr fun j => eventually_separated (L.pos (a.pick j).1)

def start := (sampling_radius a L).choose

theorem start_valid (j : Fin a.m) (t : ℝ) :
    separatedAt (L.radius (a.pick j).1) (relativeSite (max (start a L) t) (a.pick j).2.1.val) :=
  (sampling_radius a L).choose_spec _ (le_max_left _ _) j _

variable (W : TensorWindow B₀ q)

def sampled (t : ℝ) : M :=
  a.apply (observed L W (max (start a L) t))

theorem sampled_tail :
    ∀ᶠ t in atTop, sampled a L W t = a.apply (observed L W t) := by
  filter_upwards [eventually_ge_atTop (start a L)] with t ht
  rw [sampled,max_eq_right ht]

theorem sampled_continuous : Continuous (sampled a L W) := by
  change Continuous (fun t => a.read (fun j => observed L W (max (start a L) t) (a.pick j)))
  apply a.read.continuous_of_finiteDimensional.comp
  apply continuous_pi
  intro j
  apply continuous_iff_continuousAt.mpr
  intro t
  let u := a.pick j
  have e : Continuous (fun s => relativeSite (max (start a L) s) u.2.1.val) := by
    simp only [relativeSite_apply]
    fun_prop
  exact (L.smooth u.1 _ (start_valid a L j t) (W.restore u.2.2.1)
    (W.restore u.2.2.2)).continuousAt.comp
      (f:=fun s => relativeSite (max (start a L) s) u.2.1.val) (x:=t) e.continuousAt

def coefficients (j : OriginalCoeffIndex d q k) (t : ℝ) := (sampled a L W t).val j

theorem coefficients_continuous (j : OriginalCoeffIndex d q k) :
    Continuous (coefficients a L W j) :=
  (continuous_apply j).comp (continuous_subtype_val.comp (sampled_continuous a L W))

theorem coefficients_read (t : ℝ) (x y : SlotSpace q) (ω : UnitSphere₃) :
    ((originalCoefficientTable out (coefficients a L W)).extend W.read).value
        (W.restore x) (W.restore y) (sphereInput d ω) t =
      nativeCanonicalSlotTensor out (sampled a L W t).val (sphereInput d ω) x y := by
  rw [←nativeCanonicalSlotTensor_read,W.read_restore,W.read_restore]
  rfl

#print axioms XuGap.SelectedSector.sampling_radius
#print axioms XuGap.SelectedSector.start
#print axioms XuGap.SelectedSector.start_valid
#print axioms XuGap.SelectedSector.sampled
#print axioms XuGap.SelectedSector.sampled_tail
#print axioms XuGap.SelectedSector.sampled_continuous
#print axioms XuGap.SelectedSector.coefficients
#print axioms XuGap.SelectedSector.coefficients_continuous
#print axioms XuGap.SelectedSector.coefficients_read
end XuGap.SelectedSector
