import SectorGap.FieldPowers
import SectorGap.Match
import SectorGap.Projection
import SectorGap.Scalar
import WardLib.ModelPoint
import WardProof.Goal

/-!
# The registered H1 call on the same sector

This file calls MultipletChart.gap_from_continuum. It does not call
GoT.gapOfTheory, WardProof.Goal or a gap assumption. The transfer out
of the joint spectrum is adapted from WardProof.Goal and GapBack,
retaining the actual endpoint rather than an existential replacement.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Ward XuGap XuGap.NativeSchwartz Set

namespace SectorGap
open CompactChart

local instance : CompactSpace UnitSphere₃ := sphere_compact
local instance (d : ℕ) : FiniteDimensional ℂ (AngularHilbert d) := angularHilbert_finite d
local instance : CompactSpace PoleAngles := poleAngles_compact

variable {T : Theory} (h : SYM T) (A : Continuum T)

/-- These are the remaining inputs. The continuum sector, its adjoint,
the charge normalization, the tensor law and the scalar identity are
supplied by the construction and the finite comparison. -/
structure Readings (h : SYM T) (A : Continuum T) where
  I : Type
  probes : SmoothSpectators (chart A.M h) I
  site : SiteData I (Lab T)
  tests : SeparatedTests (parity A.M h A.Fr)
    (probes.separated (parity A.M h A.Fr) (real_tests A.M h) (all_tests A.M h)) site
  turns : ExteriorTurns (lorentz A.M h A.Fr) A.B
    (probes.separated (parity A.M h A.Fr) (real_tests A.M h) (all_tests A.M h)) site
  m : ℕ
  d : ℕ
  win : TensorWindow A.B m
  rows : PolynomialRows (Lab T) d m
  spaces : (turns.orbit (A.tensor h) win).testSpaces
  full : win.contains (A.special h) A.M.s
  cov : EuclideanRows (parity A.M h A.Fr) win rows
  correction : Modes (Lab T)
  K : Finset I
  size : K.card ≤ (rows.table.extend win.read).n + A.W.Φ.n + correction.n
  enough : A.adequate
    (probes.separated (parity A.M h A.Fr) (real_tests A.M h) (all_tests A.M h))
    (rows.table.extend win.read) correction K
  limit : A.comparison
    (probes.separated (parity A.M h A.Fr) (real_tests A.M h) (all_tests A.M h))
    (rows.table.extend win.read) correction K
  err : CollisionList (A.special h) A.M.s (win.poleEstimate (lorentz A.M h A.Fr)
    (probes.separated (parity A.M h A.Fr) (real_tests A.M h) (all_tests A.M h)) site rows)
  surface : SurfaceRemainders (A.special h) (cartesianModes d) (rows.table.extend win.read) A.M.s

structure Inputs (h : SYM T) (A : Continuum T) extends Readings h A where
  spacelike : GraphPair.Pairs A.M.Z.fields

/-- The scalar in the converted spin convention is φb. Keep the
nonzero proportionality in the star relation. The vacuum coefficient
of φ itself is not interchangeable with this mean. -/
theorem scalar_pin : ∃ c : ℂ, c ≠ 0 ∧ T.star T.φ = c • T.φb ∧
    ∀ z, Value T z → c * (chart A.M h).mean A.M.s = conj z := by
  obtain ⟨c,hc⟩ := h.φ_star
  have c0 : c ≠ 0 := by
    intro e
    have ss := (Proof.AdjointAlgebra Proof.RealFormDense T h).1
    have z : T.φ = 0 := by rw [← ss T.φ,hc,e,zero_smul,map_zero]
    exact h.F_ne (by simp [GoT.Theory.F,GoT.Theory.lam,z])
  obtain ⟨vev,read,_,_,_,star⟩ := Proof.VacuumValue Proof.RealFormDense T h
  refine ⟨c,c0,hc,fun z val => ?_⟩
  have pt : (chart A.M h).mean A.M.s = vev T.φb :=
    WardLib.ModelPoint.mean_s A.M (v := vev T.φb) (read T.φb)
  obtain ⟨f,hf⟩ := WardProof.StarRing.exists_test
  have ev : vev T.φ = z := mul_right_cancel₀ hf ((read T.φ f).symm.trans (val f))
  have e := star T.φ
  rw [hc,map_smul,smul_eq_mul,ev] at e
  rwa [pt]

/-- The literal even point slot for the name that is read on the two
lattices. The appended constant coordinate is zero. -/
def PointSignal (A : Continuum T) (V : T.L) (u : ℂ) : Prop :=
  ∀ x, (A.M.Z.fields.form (false,lab T V 0)).read x
    A.M.Z.fields.vacuum A.M.Z.fields.vacuum = u

include h in
theorem point_signal {V : T.L} {b z : ℂ} (eq : V = b • T.φ) (v : Value T z) :
    PointSignal A V (b * z) := by
  have parity : T.par T.φ = T.φ := (h.φ_scalar _).1
  have ev : T.par V = V := by rw [eq,map_smul,parity]
  have half : part T false V = V := by simp [part,ev]; module
  have lo : WardLib.ModelCharges.low A.M A.M.Z.fields.vacuum = T.Ω :=
    Subtype.ext A.M.vacuum
  intro x
  refine congrFun (WardLib.ModelPinned.read_unique (g := fun _ => b * z)
    ((A.M.Z.fields.form (false,lab T V 0)).continuous _ _) continuous_const ?_) x
  intro f hf
  rw [WardLib.ModelPoint.read_int A.M false V 0 f hf,lo,A.M.vacuum,
    WardLib.ModelCharges.ext_apply,half,MeasureTheory.integral_mul_const]
  simp only [ite_self,zero_mul,zero_smul,add_zero]
  rw [eq,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
    Submodule.coe_smul,inner_smul_right,v f,mul_comm _ (b*z),mul_assoc]

/-- A single threshold belongs to the output of the continuum theorem,
the spectrum in contravariant coordinates, every resulting joint
calculus, and the smooth-vector inequality. -/
structure Witness (h : SYM T) (A : Continuum T) (e : ℝ) : Prop where
  physical : PhysicalGap T e
  energy : A.M.Z.fields.susy.P 0 A.M.Z.fields.vacuum = 0
  charges : ∀ i, A.M.Z.fields.susy.Q i A.M.Z.fields.vacuum = 0 ∧
    A.M.Z.fields.susy.bar i A.M.Z.fields.vacuum = 0
  net : ∃ N : AmbientNet A.M.Z.fields, N.alg univ = ⊤
  hp : A.M.J.HP e = 0
  cut : ∀ v : T.H, A.M.J.cut e v = ⟪(T.Ω : T.H),v⟫_ℂ • (T.Ω : T.H)
  support : ∀ p ∈ jointSupport A.M.J.μ, p = 0 ∨
    (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2)
  pin : ∃ c : ℂ, c ≠ 0 ∧ T.star T.φ = c • T.φb ∧
    ∀ z, Value T z → c * (chart A.M h).mean A.M.s = conj z

theorem same_threshold (h : SYM T) (M : Model T) {e : ℝ} (he : 0 < e)
    (r : LinearMap.range (M.J.cut e).toLinearMap =
      Submodule.span ℂ ({(M.Z.fields.vacuum : T.H)} : Set T.H))
    (s : ∀ p ∈ jointSupport M.J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2)) :
    PhysicalGap T e := by
  have l : T.U.low e = Submodule.span ℂ ({(T.Ω : T.H)} : Set T.H) := by
    rw [← WardProof.Goal.cut_low M.toBase e,← M.vacuum]
    exact r
  have i := WardProof.Goal.gapped_null M.toBase (e := e)
    (fun p hp => (s p hp).imp_right And.right)
  let K := M.K
  let c : T.U.BorelCalculus := ⟨K.read,K.μ,K.finite,K.support,K.one,K.add,K.smul,K.mul,K.star,
    K.bound,K.measure,K.square,K.trans⟩
  have sp : T.U.SpectrumIn (gapped e) := by
    intro f hf v
    have a : Band.smear T.U f v = 0 := by
      rw [CalculusLaws.smear_read c,CalculusLaws.read_eq_zero c (CalculusLaws.symbol_bdd f),
        MeasureTheory.ae_iff]
      refine MeasureTheory.measure_mono_null (t := (gapped e)ᶜ) (fun p hp hg => ?_) (i v)
      exact Set.disjoint_left.mp hf (subset_tsupport _ hp) hg
    exact a
  refine ⟨he,ground_energy h.spectrum h.vacuum_trans,?_,?_,sp,⟨K⟩,
    fun J => null_off_closed J (closed_mass_set e) sp⟩
  · intro t ht v
    have a := BandFrame.invariant_low T.U ht.1 h.vacuum_trans
    have z := BandFrame.cut_perp T.U t v _ a
    rw [inner_sub_right,sub_eq_zero] at z
    have b := GoT.Point.low_mono T.U ht.2 (BandFrame.cut_mem T.U t v)
    rw [l,Submodule.mem_span_singleton] at b
    obtain ⟨w,hw⟩ := b
    rw [← hw,inner_smul_right,inner_self_eq_norm_sq_to_K,h.vacuum_norm] at z
    simpa [z] using hw.symm
  · intro w hw
    refine (Proof.EnergyDense Proof.SymbolBound T.H T.U h.spectrum).2.2.1 e he.le w
      fun v hv => ?_
    rw [l,Submodule.mem_span_singleton] at hv
    obtain ⟨z,rfl⟩ := hv
    rw [inner_smul_left,hw,mul_zero]

set_option maxHeartbeats 1200000 in
theorem registered (data : Inputs h A) : ∃ e, Witness h A e := by
  obtain ⟨g₁,g₂,g₃⟩ := WardProof.GroupFacts
  let O := data.rows.table.extend data.win.read
  let P := data.probes.separated (parity A.M h A.Fr) (real_tests A.M h) (all_tests A.M h)
  let X := A.identity P O data.correction h data.enough data.limit
  obtain ⟨e,he,hg,hq,hp,hc,r,s⟩ :=
    XuGap.MultipletChart.gap_from_continuum
      (A.tensor h) (A.ward h) (real_tests A.M h) (all_tests A.M h) (names A.M h)
      (GraphPair.ambient data.spacelike) (dagger A.M h) (fz_dagger (dagger A.M h) 2)
      (by norm_num : (2:ℝ) ≠ 0) (fz_identity (fields A.M h) (by norm_num : (2:ℝ) ≠ 0)) (A.stress h) data.probes data.tests data.turns
      data.spaces data.full data.cov X data.err data.surface
  rw [A.M.vacuum] at hc
  exact ⟨e,same_threshold h A.M he r s,hg,hq,
    ⟨GraphPair.ambient data.spacelike,Pure.whole h A.M _⟩,hp,hc,s,scalar_pin h A⟩

/-- A sector-wise condition, containing no spectral conclusion. -/
def Ready (T : Theory) : Prop :=
  ∀ h : SYM T, ∃ A : Continuum T, Nonempty (Inputs h A)

theorem ready_of_all (f : ∀ (h : SYM T) (A : Continuum T), Nonempty (Inputs h A)) :
    Ready T := fun sy => (continuum sy).elim fun B => ⟨B,f sy B⟩

/-- A sufficient formulation which uses the constructed continuum data.
Either the three scalar moment readings or the single-field factorial
bound supplies the bounded locality hypothesis. -/
def Measured (T : Theory) : Prop :=
  (WordRange.Moments T ∨ WordRange.Alternating T) ∧ ∀ h : SYM T, ∃ A : Continuum T, Nonempty (Readings h A)

theorem Measured.ready (a : Measured T) : Ready T := by
  intro sy
  obtain ⟨B,⟨data⟩⟩ := a.2 sy
  exact ⟨B,⟨⟨data,WordRange.pairs sy B.M (a.1.elim id fun g => WordRange.moments_of_powers sy B.M (WordRange.powers sy g))⟩⟩⟩

/-- E4 works for every continuum model. Choose one with the registered
measurements if those are available, so the two conclusions can refer
to the identical projection-valued measure. -/
theorem choose_ready (sy : SYM T) :
    ∃ B : Continuum T, Ready T → Nonempty (Inputs sy B) := by
  by_cases k : Ready T
  · obtain ⟨B,d⟩ := k sy
    exact ⟨B,fun _ => d⟩
  obtain ⟨B⟩ := continuum sy
  exact ⟨B,fun r => (k r).elim⟩

def Applied (T : Theory) : Prop :=
  ∃ (h : SYM T) (A : Continuum T), Nonempty (Inputs h A) ∧ ∃ e, Witness h A e

theorem apply_here (h : SYM T) (ready : Ready T) : Applied T := by
  obtain ⟨B,⟨data⟩⟩ := ready h
  exact ⟨h,B,⟨data⟩,registered h B data⟩

theorem Applied.gap (a : Applied T) : MassGap T := by
  obtain ⟨_,_,_,e,k⟩ := a
  exact ⟨e,k.physical.positive,k.physical.spectrum,k.physical.form⟩

end SectorGap

#print axioms SectorGap.scalar_pin
#print axioms SectorGap.point_signal
#print axioms SectorGap.same_threshold
#print axioms SectorGap.registered
#print axioms SectorGap.ready_of_all
#print axioms SectorGap.Measured.ready
#print axioms SectorGap.choose_ready
#print axioms SectorGap.apply_here
#print axioms SectorGap.Applied.gap
