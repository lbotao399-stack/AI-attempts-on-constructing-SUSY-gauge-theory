import IntegerMeshCovariance

/-! Link literal finite covariance to the *actual nearest mesh displacement*
of the locked Step17 compact limit receiver. Endpoint supports with a strict
physical margin give eventual no-wrap covariance before the cutoff limit.
The chosen cutoff/period source itself (and its corrected contacts) is not
identified with the bare literal correlation by this module. -/
set_option autoImplicit false
noncomputable section
open Paper Step17Prep Step17Prep.Finite Step18.Canonical Filter
open scoped Topology SchwartzMap
namespace Step17Prep.NoWrap
variable {k : ℕ}

/-- The same floor meshIndex used by the locked Step17 limit receiver has
coordinatewise error strictly less than one actual lattice spacing. -/
theorem mesh_floor_error (a : ℝ) (ha : 0<a) (v : Paper.Space) (μ : Fin 4) :
    0 ≤ v μ - meshVector a (meshIndex a v) μ ∧
      v μ - meshVector a (meshIndex a v) μ < a := by
  change 0 ≤ v μ - a*(⌊v μ / a⌋:ℝ) ∧ v μ - a*(⌊v μ / a⌋:ℝ) < a
  have h₁ := Int.floor_le (v μ / a)
  have h₂ := Int.lt_floor_add_one (v μ / a)
  rw [le_div_iff₀ ha] at h₁
  rw [div_lt_iff₀ ha] at h₂
  exact ⟨by linarith,by linarith⟩

/-- A fixed coordinatewise compact support bound for original and exact real
translated test. This is a genuine margin criterion, not pairwise separation. -/
def EndpointBound (f : JointTest k) (v : Paper.Space) (B : ℝ) : Prop :=
  ∀ x ∈ tsupport f, ∀ j μ, |x j μ| ≤ B ∧ |x j μ+v μ| ≤ B

/-- Compactness gives a finite endpoint bound in every coordinate for every
fixed real displacement. No assumptions about the labels or support ordering. -/
theorem endpointBound_of_compact (f : JointTest k) (hf : HasCompactSupport f)
    (v : Paper.Space) : ∃ B : ℝ, 0 ≤ B ∧ EndpointBound f v B := by
  obtain ⟨r,hr⟩ := hf.isCompact.isBounded.subset_closedBall (0 : Configuration k)
  let B := |r|+‖v‖
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro x hx j μ
  have hxr : ‖x‖ ≤ r := by simpa using hr hx
  have hj : ‖x j‖ ≤ ‖x‖ := norm_le_pi_norm x j
  have hμ : |x j μ| ≤ ‖x j‖ := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (x j) μ)
  have hvμ : |v μ| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le v μ)
  constructor
  · dsimp [B]
    linarith [le_abs_self r,norm_nonneg v]
  · calc
      _ ≤ |x j μ|+|v μ| := abs_add_le _ _
      _ ≤ B := by dsimp [B]; linarith [le_abs_self r]

/-- Finite margin lemma: if a is smaller than the spare margin and the
physical period is larger than the two endpoint boxes plus that margin,
then both literal sampled profiles fit in the actual centered period. -/
theorem nearest_mesh_fits (N : ℕ+) (a : ℝ) (ha : 0<a)
    (f : JointTest k) (v : Paper.Space) (B δ : ℝ) (_hδ : 0<δ) (hsmall : a<δ)
    (hbig : 2*(B+δ) < a*(N.val:ℝ)) (hb : EndpointBound f v B) :
    Fits N a f ∧ Fits N a (translateTest (meshVector a (meshIndex a v)) f) := by
  constructor
  · intro x hx j μ
    obtain ⟨hx₁,_⟩ := hb x hx j μ
    obtain ⟨hl,hu⟩ := abs_le.mp hx₁
    exact ⟨by linarith,by linarith⟩
  · intro x hx j μ
    let z := meshVector a (meshIndex a v)
    let y : Configuration k := x-(fun _ => z)
    have hy : y ∈ tsupport f := by
      rw [tsupport_translateTest] at hx
      exact hx
    obtain ⟨_,hxy⟩ := hb y hy j μ
    obtain ⟨e₁,e₂⟩ := mesh_floor_error a ha v μ
    have he : |z μ-v μ| ≤ δ := by
      apply abs_le.mpr
      change 0≤v μ-z μ at e₁
      change v μ-z μ<a at e₂
      exact ⟨by linarith,by linarith⟩
    have heq : x j μ = (y j μ+v μ)+(z μ-v μ) := by
      change x j μ = (x j μ-z μ+v μ)+(z μ-v μ)
      ring
    have hxB : |x j μ| ≤ B+δ := by
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add hxy he)
    obtain ⟨hl,hu⟩ := abs_le.mp hxB
    exact ⟨by linarith,by linarith⟩

/-- Actual bare Target covariance on the selected nearest mesh family. This
can be used for fixed sufficiently large periods with a margin, or along a
joint sequence with growing physical volume. The equality holds before the
cutoff limit, with the same N,a,β,c,Z and original signed denominator. -/
theorem eventually_nearest_mesh_covariance
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (halim : Tendsto a atTop (𝓝 0)) (c : SU2 → ℝ)
    (Z : ℕ → Matrix Paper.Field Paper.Field ℂ) (hZ : ∀ j, PreservesParity (Z j))
    (l : Fin k → Paper.Field) (f : JointTest k) (v : Paper.Space)
    (B δ : ℝ) (hδ : 0<δ) (hb : EndpointBound f v B)
    (hbig : ∀ᶠ j in atTop, 2*(B+δ) < a j*((N j).val:ℝ)) :
    ∀ᶠ j in atTop,
      latticeCorrelation (N := N j) (a j) (β j) c (Z j) l
        (translateTest (meshVector (a j) (meshIndex (a j) v)) f) =
      latticeCorrelation (N := N j) (a j) (β j) c (Z j) l f := by
  filter_upwards [halim.eventually_lt_const hδ,hbig] with j hj hBj
  obtain ⟨hf,hg⟩ := nearest_mesh_fits (N j) (a j) (ha j) f v B δ hδ hj hBj hb
  exact latticeCorrelation_mesh_noWrap (a j) (β j) (ha j) c (Z j) (hZ j) l f (meshIndex (a j) v) hf hg

/-- In the actual target regime a→0 and N a→∞, every fixed compact joint test
and fixed real displacement eventually has the no-wrap mesh covariance, with
no separately supplied support margin. This establishes a useful literal
finite supplier; no exchange of the physical cutoff/volume limits is asserted. -/
theorem eventually_nearest_mesh_growing_period
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (halim : Tendsto a atTop (𝓝 0))
    (hperiod : Tendsto (fun j => a j*((N j).val:ℝ)) atTop atTop) (c : SU2 → ℝ)
    (Z : ℕ → Matrix Paper.Field Paper.Field ℂ) (hZ : ∀ j, PreservesParity (Z j))
    (l : Fin k → Paper.Field) (f : JointTest k) (hf : HasCompactSupport f) (v : Paper.Space) :
    ∀ᶠ j in atTop,
      latticeCorrelation (N := N j) (a j) (β j) c (Z j) l
        (translateTest (meshVector (a j) (meshIndex (a j) v)) f) =
      latticeCorrelation (N := N j) (a j) (β j) c (Z j) l f := by
  obtain ⟨B,hB,hb⟩ := endpointBound_of_compact f hf v
  exact eventually_nearest_mesh_covariance N a β ha halim c Z hZ l f v B 1 one_pos hb
    (hperiod.eventually (eventually_gt_atTop (2*(B+1))))

#print axioms mesh_floor_error
#print axioms endpointBound_of_compact
#print axioms nearest_mesh_fits
#print axioms eventually_nearest_mesh_covariance
#print axioms eventually_nearest_mesh_growing_period
end Step17Prep.NoWrap
