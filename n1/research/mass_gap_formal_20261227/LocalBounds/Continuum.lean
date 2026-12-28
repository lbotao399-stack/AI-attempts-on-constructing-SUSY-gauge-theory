import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import LocalBounds.Small
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import LocalBounds.Hook
import LocalBounds.Compose
import LocalBounds.Bounded
import XuGap.EnergyEndpoint
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.ProdL2
import XuGap.Anomaly
import XuGap.ChargeBounds
import XuGap.ScaledField
import XuGap.TensorGap
import XuGap.OddBox
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Module

/-!
# The common physical domain (Xu §3, Appendix C.1)

One positive-metric vacuum sector. All unbounded products below are on
the same smooth energy submodule. The two-sided polynomial estimate is
an input on forms. There is no one-sided estimate on a point field.
Smooth smears and their finite words have full-output columns.

Hamiltonian.sector constructs the common domain from a self-adjoint
generator. PointFamily.build constructs the smears and the graded
family from point data and strong locality on the generating graphs.
Chart.smear treats both spacetime and individual time lines.
Fields.energy_cyclic upgrades ordinary Hilbert density using positivity.
Currents supplies the physical Hook integrals and the translation law.
The final mass-gap corollary in that section has additional hypotheses.

The bounded right columns use the closed graph theorem. In particular
no separate continuity assumption is needed for a word on smooth vectors.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap.Continuum
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H}

local notation "Op" => H →L[ℂ] H
local notation "EndD" => Module.End ℂ D
local notation "adj" => ContinuousLinearMap.adjoint

/-- Membership in the domain of the n-th power of 1 + G.
Only vectors in the domain of G may take a step. -/
def powerDomain (G : H →ₗ.[ℂ] H) : ℕ → H → Prop
  | 0, _ => True
  | n+1, x => ∃ h : x ∈ G.domain, powerDomain G n (x + G ⟨x,h⟩)

/-- A coordinate-free presentation of the whole intersection of domains.
The spectral projection laws are the A2 input, on this very restriction.
The normalization excludes the zero Hilbert space. -/
structure Sector (D : Submodule ℂ H) [CompleteSpace H] where
  G : H →ₗ.[ℂ] H
  self : IsSelfAdjoint G
  smooth : ∀ x : H, x ∈ D ↔ ∀ n, powerDomain G n x
  energy : Module.End ℂ D
  action : ∀ x : D, ((x : H), (energy x : H)) ∈ G.graph
  P : ℝ → H →L[ℂ] H
  cut : EnergyCut energy P
  exhaust : ∀ x, Tendsto (fun n : ℕ => P n x) atTop (𝓝 x)
  Ω : D
  unit : ‖Ω‖ = 1
  ground : energy Ω = 0
  unique : ∀ x, energy x = 0 → (x : H) ∈ Submodule.span ℂ ({(Ω : H)} : Set H)

variable [CompleteSpace H] (s : Sector D)

include s in
theorem Sector.dense : Dense (D : Set H) := by
  intro x
  exact mem_closure_of_tendsto (s.exhaust x)
    (Eventually.of_forall fun n => s.cut.domain n (Nat.cast_nonneg _) x)


/-! ## Constructing the common submodule from the physical Hamiltonian -/

namespace Hamiltonian
variable (G : H →ₗ.[ℂ] H)

def level : ℕ → Submodule ℂ H
  | 0 => ⊤
  | n+1 => ((level n).comap (G.domain.subtype + G.toFun)).map G.domain.subtype

omit [CompleteSpace H] in
theorem level_iff (x : H) (n : ℕ) : x ∈ level G n ↔ powerDomain G n x := by
  induction n generalizing x with
  | zero => simp [level,powerDomain]
  | succ n ih =>
    rw [level,powerDomain]
    constructor
    · rintro ⟨y,hy,ey⟩
      change (y:H) = x at ey
      subst x
      exact ⟨y.property,(ih _).mp hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨x,hx⟩,(ih _).mpr hy,rfl⟩

def smooth : Submodule ℂ H := ⨅ n, level G n

omit [CompleteSpace H] in
theorem smooth_iff (x : H) : x ∈ smooth G ↔ ∀ n, powerDomain G n x := by
  simp only [smooth,Submodule.mem_iInf,level_iff]

omit [CompleteSpace H] in
theorem in_domain : smooth G ≤ G.domain := by
  intro x hx
  exact ((smooth_iff G x).mp hx 1).choose

def includeCore : smooth G →ₗ[ℂ] G.domain := Submodule.inclusion (in_domain G)

omit [CompleteSpace H] in
theorem stable (x : smooth G) : G (includeCore G x) ∈ smooth G := by
  have h : (x:H) + G (includeCore G x) ∈ smooth G := by
    rw [smooth_iff]
    intro n
    obtain ⟨_,hn⟩ := (smooth_iff G x).mp x.property (n+1)
    exact hn
  simpa only [add_sub_cancel_left] using (smooth G).sub_mem h x.property

def energy : Module.End ℂ (smooth G) :=
  (G.toFun.comp (includeCore G)).codRestrict (smooth G) (stable G)

omit [CompleteSpace H] in
theorem action (x : smooth G) : ((x : H),(energy G x : H)) ∈ G.graph :=
  G.mem_graph_iff.mpr ⟨includeCore G x,rfl,rfl⟩

omit [CompleteSpace H] in
theorem ground_mem {v : H} (h : (v,0) ∈ G.graph) : v ∈ smooth G := by
  obtain ⟨x,hx,h0⟩ := G.mem_graph_iff.mp h
  change (x:H) = v at hx
  change G x = 0 at h0
  subst v
  rw [smooth_iff]
  intro n
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [powerDomain]
    exact ⟨x.property,by simpa only [h0,add_zero] using ih⟩

omit [CompleteSpace H] in
theorem ground_zero {v : H} (h : (v,0) ∈ G.graph) :
    energy G ⟨v,ground_mem G h⟩ = 0 := by
  obtain ⟨x,hx,h0⟩ := G.mem_graph_iff.mp h
  have e : includeCore G ⟨v,ground_mem G h⟩ = x := Subtype.ext hx.symm
  apply Subtype.ext
  change G (includeCore G ⟨v,ground_mem G h⟩) = 0
  rw [e]
  exact h0

/-- Supply the spectral input for this restriction and a normalized
simple ground state. Neither D nor the restricted energy action must be
guessed by the caller. -/
def sector (self : IsSelfAdjoint G) (P : ℝ → Op) (cut : EnergyCut (energy G) P)
    (exhaust : ∀ v, Tendsto (fun n : ℕ => P n v) atTop (𝓝 v))
    (vac : H) (unit : ‖vac‖ = 1) (ground : (vac,0) ∈ G.graph)
    (simple : ∀ v : H, (v,0) ∈ G.graph → v ∈ Submodule.span ℂ ({vac} : Set H)) :
    Sector (smooth G) where
  G := G
  self := self
  smooth := smooth_iff G
  energy := energy G
  action := action G
  P := P
  cut := cut
  exhaust := exhaust
  Ω := ⟨vac,ground_mem G ground⟩
  unit := unit
  ground := ground_zero G ground
  unique x hx := simple x (by simpa only [hx,Submodule.coe_zero] using action G x)

end Hamiltonian

theorem Sector.common (s : Sector D) : D = Hamiltonian.smooth s.G := by
  ext u
  exact (s.smooth u).trans (Hamiltonian.smooth_iff s.G u).symm

theorem Sector.symmetry : CoreAdjoint s.energy s.energy := by
  intro x y
  have h := LinearPMap.adjoint_isFormalAdjoint s.self.dense_domain
  rw [show s.G.adjoint = s.G from s.self] at h
  obtain ⟨a,ha,hx⟩ := s.G.mem_graph_iff.mp (s.action x)
  obtain ⟨b,hb,hy⟩ := s.G.mem_graph_iff.mp (s.action y)
  simpa only [ha,hb,hx,hy] using h a b

theorem Sector.nest {e t : ℝ} (he : 0 ≤ e) (het : e ≤ t) (x : H) :
    s.P t (s.P e x) = s.P e x := by
  apply s.cut.of_powers (he.trans het) (ψ := s.cut.core he x) ‖s.cut.core he x‖
  intro n
  exact (s.cut.low_powers he (s.cut.core_fixed he x) n).2.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he het n) (norm_nonneg _))

theorem Sector.fix {e : ℝ} (he : 0 ≤ e) : s.P e s.Ω = (s.Ω : H) := by
  apply s.cut.of_powers he ‖s.Ω‖
  rintro (_ | n)
  · simp
  rw [pow_succ, Module.End.mul_apply, s.ground, map_zero, norm_zero]
  positivity

theorem Sector.projection {e : ℝ} (he : 0 ≤ e) :
    adj (s.P e) * s.P e = s.P e := by
  have h : adj (s.P e) = s.P e := by
    ext x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right, s.cut.hermitian e he]
  rw [h]
  exact ContinuousLinearMap.ext (s.cut.idem e he)

/-- The actual *-algebra for the external legs. The unrestricted ring of
all algebraic endomorphisms need not have an adjoint on D. -/
def algebra (D : Submodule ℂ H) : Subalgebra ℂ (Module.End ℂ D) where
  carrier := {A | ∃ B, CoreAdjoint A B}
  add_mem' := by
    rintro A B ⟨U,h⟩ ⟨V,k⟩
    exact ⟨U+V,fun x y => by
      rw [LinearMap.add_apply,LinearMap.add_apply,inner_add_left,inner_add_right,h,k]⟩
  mul_mem' := by
    rintro A B ⟨U,h⟩ ⟨V,k⟩
    exact ⟨V*U,h.mul k⟩
  algebraMap_mem' := by
    intro z
    refine ⟨conj z • (1 : Module.End ℂ D),fun x y => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,
      LinearMap.smul_apply,inner_smul_left,inner_smul_right,Module.End.one_apply,Module.End.one_apply]

abbrev Ops (D : Submodule ℂ H) := ↥(algebra D)

namespace Ops
variable (A B : Ops D)

def act : EndD := A.val

def dagger : Ops D :=
  let h : ∃ B, CoreAdjoint A.act B := A.property
  ⟨h.choose, A.act, fun x y => by
    rw [← inner_conj_symm, ← h.choose_spec, inner_conj_symm]⟩

omit [CompleteSpace H] in
theorem pair : CoreAdjoint A.act A.dagger.act :=
  (show ∃ B, CoreAdjoint A.act B from A.property).choose_spec

omit [CompleteSpace H] in
theorem involution : A.dagger.dagger = A := by
  apply Subtype.ext
  exact A.dagger.pair.unique fun x y => by
    rw [← inner_conj_symm, ← A.pair, inner_conj_symm]
    rfl

omit [CompleteSpace H] in
theorem reverse : (A * B).dagger = B.dagger * A.dagger := by
  apply Subtype.ext
  exact (A*B).pair.unique (A.pair.mul B.pair)

def unbounded : H →ₗ.[ℂ] H := ⟨D,D.subtype.comp A.act⟩

omit [CompleteSpace H] in
theorem graph :
    (A.unbounded.graph : Set (H × H)) = range (fun x : D => ((x : H),(A.act x : H))) := by
  ext z
  exact A.unbounded.mem_graph_iff'

omit [CompleteSpace H] in
/-- Passing the adjoint relation to the closure in the ambient product. -/
theorem graph_pair {z : H × H} (hz : z ∈ A.unbounded.graph.topologicalClosure)
    (y : D) : ⟪z.2,(y : H)⟫_ℂ = ⟪z.1,(A.dagger.act y : H)⟫_ℂ := by
  have hc : IsClosed {p : H × H | ⟪p.2,(y : H)⟫_ℂ = ⟪p.1,(A.dagger.act y : H)⟫_ℂ} :=
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  refine closure_minimal ?_ hc hz
  change (A.unbounded.graph : Set (H × H)) ⊆ _
  rw [A.graph]
  rintro _ ⟨x,rfl⟩
  exact A.pair x y

omit [CompleteSpace H] in
theorem closable (hd : Dense (D : Set H)) : A.unbounded.IsClosable := by
  refine ⟨A.unbounded.graph.topologicalClosure.toLinearPMap,?_⟩
  rw [Submodule.toLinearPMap_graph_eq]
  intro z hz h
  apply hd.eq_of_inner_left
  intro y
  rw [A.graph_pair hz, h, inner_zero_left, inner_zero_left]

theorem closed (hd : Dense (D : Set H)) :
    A.unbounded.closure.IsClosed ∧ A.unbounded.closure.HasCore D ∧
    A.unbounded.closure ≤ A.dagger.unbounded.adjoint := by
  refine ⟨(A.closable hd).closure_isClosed,A.unbounded.closureHasCore,?_⟩
  apply LinearPMap.IsFormalAdjoint.le_adjoint (show Dense (A.dagger.unbounded.domain : Set H) from hd)
  apply LinearPMap.IsFormalAdjoint.symm
  intro x y
  have hz := A.unbounded.closure.mem_graph x
  rw [← (A.closable hd).graph_closure_eq_closure_graph] at hz
  exact A.graph_pair hz y

/-- For any bounded input map whose image is smooth, the output of an
adjointable smooth operator is bounded in H, with no output projection. -/
def column (hd : Dense (D : Set H)) (V : Op) (hV : ∀ x, V x ∈ D) : Op :=
  let L := V.toLinearMap.codRestrict D hV
  let B := D.subtype.comp (A.act.comp L)
  { toLinearMap := B
    cont := by
      apply B.continuous_of_seq_closed_graph
      intro u x y hu hy
      apply hd.eq_of_inner_left
      intro z
      have h := ((V.continuous.tendsto x).comp hu).inner (𝕜 := ℂ)
        (tendsto_const_nhds (x := (A.dagger.act z : H)))
      have g := hy.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (z : H)))
      exact (tendsto_nhds_unique (g.congr' (Eventually.of_forall
        fun n => A.pair (L (u n)) z)) h).trans (A.pair (L x) z).symm }

end Ops

namespace Sector
variable {e t : ℝ}

def right (he : 0 ≤ e) (A : Ops D) : Op :=
  A.column s.dense (s.P e) (s.cut.domain e he)

def rightStar (he : 0 ≤ e) (A : Ops D) : Op := s.right he A.dagger

def compress (he : 0 ≤ e) : Ops D →ₗ[ℝ] (H →L[ℂ] H) where
  toFun A := s.P e * s.right he A
  map_add' A B := by
    ext x
    exact map_add (s.P e) (s.right he A x) (s.right he B x)
  map_smul' c A := by
    ext x
    exact map_smul ((s.P e).restrictScalars ℝ) c (s.right he A x)

theorem product (he : 0 ≤ e) (A B : Ops D) :
    s.compress he (A * B) = adj (s.rightStar he A) * s.right he B := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.adjoint_inner_right]
  change ⟪x,s.P e (A.act (B.act (s.cut.core he y)) : H)⟫_ℂ = _
  rw [← s.cut.hermitian e he]
  exact (show CoreAdjoint A.dagger.act A.act from by
    simpa only [A.involution] using A.dagger.pair) (s.cut.core he x) (B.act (s.cut.core he y)) |>.symm

def Hamiltonian : Ops D := ⟨s.energy,s.energy,s.symmetry⟩

def HP (d : ℝ) : Op := if h : 0 ≤ d then s.right h s.Hamiltonian else 0

theorem HP_apply (he : 0 ≤ e) (x : H) :
    s.HP e x = (s.energy (s.cut.core he x) : H) := by rw [HP,dif_pos he]; rfl

theorem vac (he : 0 ≤ e) : s.right he s.Hamiltonian s.Ω = 0 := by
  change (s.energy (s.cut.core he s.Ω) : H) = 0
  rw [show s.cut.core he s.Ω = s.Ω from Subtype.ext (s.fix he), s.ground]
  rfl

theorem ham (he : 0 ≤ e) (A : Ops D) :
    s.compress he (s.Hamiltonian * A) s.Ω = s.HP e (s.right he A s.Ω) := by
  rw [s.HP_apply he]
  exact s.cut.reduce e he (A.act (s.cut.core he s.Ω))

theorem unique_low (he : 0 < e) (x : H) (h : s.HP e x = 0) :
    s.P e x ∈ Submodule.span ℂ ({(s.Ω : H)} : Set H) := by
  rw [s.HP_apply he.le] at h
  exact s.unique (s.cut.core he.le x) (Subtype.ext h)

end Sector


/-! ## From forms to finite-energy blocks -/

/-- Matrix element in the convention ⟪bra, A ket⟫.
The bound is only requested on two cut vectors. -/
structure Point (s : Sector D) where
  form : D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ
  cost : ℝ
  order : ℕ
  nonneg : 0 ≤ cost
  poly : ∀ (e : ℝ), 0 < e → ∀ u v : D, s.P e u = (u : H) → s.P e v = (v : H) →
    ‖form u v‖ ≤ cost * (1+e)^order * ‖u‖ * ‖v‖

variable {s}
namespace Point
variable (A : Point s) {e t : ℝ}

def onBand (he : 0 < e) : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ where
  toFun x := (A.form (s.cut.core he.le x)).comp (s.cut.core he.le)
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

theorem onBand_bound (he : 0 < e) (x y : H) :
    ‖A.onBand he x y‖ ≤ A.cost * (1+e)^A.order * ‖x‖ * ‖y‖ := by
  have hc := A.nonneg
  refine (A.poly e he _ _ (s.cut.core_fixed he.le x) (s.cut.core_fixed he.le y)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (s.cut.core_contract he.le x)
    (by positivity)) (s.cut.core_contract he.le y) (norm_nonneg _) (by positivity)

/-- Riesz representation, with an adjoint to put the operator on the ket. -/
def block (e : ℝ) : Op :=
  if he : 0 < e then adj (InnerProductSpace.continuousLinearMapOfBilin
    ((A.onBand he).mkContinuous₂ _ (A.onBand_bound he))) else 0

theorem matrix (he : 0 < e) (x y : H) :
    ⟪x,A.block e y⟫_ℂ = A.form (s.cut.core he.le x) (s.cut.core he.le y) := by
  rw [block,dif_pos he,ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

theorem bound (he : 0 < e) : ‖A.block e‖ ≤ A.cost * (1+e)^A.order := by
  have hc := A.nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  by_cases h : A.block e y = 0
  · rw [h,norm_zero]; positivity
  have p := A.onBand_bound he (A.block e y) y
  change ‖A.form _ _‖ ≤ _ at p
  rw [← A.matrix he,mul_right_comm (A.cost * _) ‖A.block e y‖] at p
  have q := (Complex.re_le_norm _).trans p
  have a : (⟪A.block e y,A.block e y⟫_ℂ).re = ‖A.block e y‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [a,sq] at q
  exact le_of_mul_le_mul_right q (norm_pos_iff.mpr h)

theorem restrict (he : 0 < e) (het : e ≤ t) :
    A.block e = (s.P e).comp ((A.block t).comp (s.P e)) := by
  ext y
  apply ext_inner_left ℂ
  intro x
  have h (v : H) : s.cut.core (he.trans_le het).le (s.P e v) = s.cut.core he.le v :=
    Subtype.ext (s.nest he.le het v)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← s.cut.hermitian e he.le,A.matrix he,A.matrix (he.trans_le het),h,h]

/-- The exponent-zero instance needs no infrared assumption.
A nonzero dimension is supplied separately by the low-energy analysis. -/
theorem growth : FieldGrowth A.block 0 (A.cost * 2^A.order) A.order := by
  have hc := A.nonneg
  refine ⟨le_rfl, by positivity, ?_, ?_⟩
  · intro e he h1
    rw [Real.rpow_zero,mul_one]
    exact (A.bound he).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : 1+e ≤ 2) _) hc)
  · intro e he
    exact (A.bound (zero_lt_one.trans_le he)).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hc (one_le_pow₀ (by norm_num))) (by positivity))

theorem adjoint_block {B : Point s}
    (pair : ∀ x y, B.form x y = conj (A.form y x)) (he : 0 < e) :
    B.block e = adj (A.block e) := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [B.matrix he, pair,← A.matrix he,inner_conj_symm,ContinuousLinearMap.adjoint_inner_right]

end Point

/-- A2 identifies the finite-energy translations with the restrictions
of one full translation action. U acts on vectors in the weak formula.
No operator-norm continuity is required of the full translation group. -/
structure Motion (s : Sector D) where
  U : Spacetime → H →L[ℂ] H
  zero : U 0 = 1
  add : ∀ x y, U (x+y) = U x * U y
  unitary : ∀ x, ContinuousLinearMap.adjoint (U x) = U (-x)
  strong : ∀ v, Continuous (fun x => U x v)
  domain : ∀ x (v : D), U x v ∈ D
  tr : ℝ → Translations H
  right : ∀ b, 0 < b → ∀ x v, s.P b ((tr b).R x v) = U x (s.P b v)
  left : ∀ b, 0 < b → ∀ x v, s.P b (ContinuousLinearMap.adjoint ((tr b).L x) v) =
    U x (s.P b v)

namespace Motion
variable (m : Motion s) {d b : ℝ}

def move (x : Spacetime) (v : D) : D := ⟨m.U x v,m.domain x v⟩

abbrev sliceOrbit (Q V W : Op) (b : ℝ) (x : Spacetime) :=
  (Q * (m.tr b).L x) * W * ((m.tr b).R x * V)

end Motion


/-! ## Real compact tests and the generators of the graded algebra -/

abbrev I := Fin 4
abbrev X := Spacetime
def basis (i : I) : X := Pi.single i 1

/-- The test type may be Hook.S. Its linear reads are only constrained
on compact tests. The two operations below are evaluation and the
ordinary lower-index spacetime derivative. -/
structure Tests (S : Type*) [AddCommGroup S] [Module ℝ S] where
  val : S →ₗ[ℝ] (X → ℝ)
  smooth : ∀ f, ContDiff ℝ ∞ (val f)
  D : I → Module.End ℝ S
  deriv : ∀ i f x, val (D i f) x = fderiv ℝ (val f) x (basis i)
  full : ∀ f : X → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∃ g, val g = f

variable {S : Type*} [AddCommGroup S] [Module ℝ S] (t : Tests S)

def Tests.compact : Submodule ℝ S where
  carrier := {f | HasCompactSupport (t.val f)}
  zero_mem' := by simp [HasCompactSupport.zero]
  add_mem' := by
    intro f g hf hg
    rw [mem_setOf_eq,map_add]
    exact (show HasCompactSupport (t.val f) from hf).add hg
  smul_mem' := by
    intro c f hf
    rw [mem_setOf_eq,map_smul]
    exact (show HasCompactSupport (t.val f) from hf).comp_left
      (g := fun x : ℝ => c • x) (smul_zero c)

theorem Tests.deriv_mem (i : I) {f : S} (h : f ∈ t.compact) : t.D i f ∈ t.compact := by
  change HasCompactSupport (t.val _)
  rw [show t.val (t.D i f) = (fun L : X →L[ℝ] ℝ => L (basis i)) ∘ fderiv ℝ (t.val f)
    from funext (t.deriv i f)]
  exact ((show HasCompactSupport (t.val f) from h).fderiv ℝ).comp_left rfl

def space : X →L[ℝ] Spatial :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => x j.succ)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def Apart (V W : Set X) :=
  ∀ x ∈ V, ∀ y ∈ W, |x 0 - y 0| < ‖space x - space y‖

/-- The grading is implemented on the ambient Hilbert space. -/
structure Grading (s : Sector D) where
  Γ : H →L[ℂ] H
  self : ContinuousLinearMap.adjoint Γ = Γ
  square : Γ * Γ = 1
  invariant : ∀ v : D, Γ v ∈ D
  evenVac : Γ s.Ω = (s.Ω : H)
  energy : ∀ e, 0 ≤ e → Commute Γ (s.P e)

def Grading.core (g : Grading s) : EndD :=
  (g.Γ.toLinearMap.comp D.subtype).codRestrict D g.invariant

def sign (odd : Bool) : ℂ := if odd then -1 else 1

variable {t} {m : Motion s} {Λ : Type*}

/-- Real smears of the generating fields. A field and its conjugate
are labels in one family. Both act on D, the pairing is only assumed
at a point. Locality is imposed on spacelike compact supports. -/
structure Fields (m : Motion s) (t : Tests S) (Λ : Type*) where
  grade : Grading s
  parity : Λ → Bool
  dual : Λ → Λ
  involutive : Function.Involutive dual
  parity_dual : ∀ a, parity (dual a) = parity a
  point : Λ → Point s
  conjugate : ∀ a u v, (point (dual a)).form u v = conj ((point a).form v u)
  smear : Λ → t.compact →ₗ[ℝ] Module.End ℂ D
  integrable : ∀ a (f : t.compact) (u v : D),
    Integrable (fun x => (t.val f x : ℂ) * (point a).form (m.move x u) (m.move x v))
  weak : ∀ a f (u v : D), ⟪u,smear a f v⟫_ℂ =
    ∫ x, (t.val f x : ℂ) * (point a).form (m.move x u) (m.move x v)
  homogeneous : ∀ a f, grade.core * smear a f = sign (parity a) • (smear a f * grade.core)
  local_comm : ∀ a b (f g : t.compact), Apart (tsupport (t.val f)) (tsupport (t.val g)) →
    smear a f * smear b g = sign (parity a && parity b) • (smear b g * smear a f)

namespace Fields
variable (F : Fields m t Λ)

theorem paired (a : Λ) (f : t.compact) :
    CoreAdjoint (F.smear a f) (F.smear (F.dual a) f) := by
  intro x y
  rw [← inner_conj_symm,F.weak,F.weak,← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_mul,Complex.conj_ofReal,F.conjugate]

def generator (a : Λ) : t.compact →ₗ[ℝ] Ops D where
  toFun f := ⟨F.smear a f,F.smear (F.dual a) f,F.paired a f⟩
  map_add' f g := Subtype.ext (map_add (F.smear a) f g)
  map_smul' c f := Subtype.ext (map_smul (F.smear a) c f)

/-- Arbitrary extension to match the ordinary stress test interface.
All physical identities below quantify over the compact submodule. -/
def read (a : Λ) : S →ₗ[ℝ] Ops D := (F.generator a).exists_extend.choose

theorem read_eq (a : Λ) {f : S} (hf : f ∈ t.compact) :
    F.read a f = F.generator a ⟨f,hf⟩ :=
  DFunLike.congr_fun (F.generator a).exists_extend.choose_spec ⟨f,hf⟩

theorem generator_star (a : Λ) (f : t.compact) :
    (F.generator a f).dagger = F.generator (F.dual a) f := by
  apply Subtype.ext
  exact (F.generator a f).pair.unique (F.paired a f)

theorem dual_read (a : Λ) {f : S} (hf : f ∈ t.compact) :
    (F.read a f).dagger = F.read (F.dual a) f := by
  rw [F.read_eq a hf,F.read_eq _ hf,F.generator_star]

theorem close_pair (a : Λ) (f : t.compact) :
    (F.generator a f).unbounded.closure.IsClosed ∧
    (F.generator a f).unbounded.closure.HasCore D ∧
    (F.generator a f).unbounded.closure ≤
      (F.generator (F.dual a) f).unbounded.adjoint := by
  rw [← F.generator_star]
  exact (F.generator a f).closed s.dense

/-- Every generator, including an adjoint, is smeared against an actual
compact test. The empty product acts as the identity. -/
def word (w : List (Λ × t.compact)) : Ops D :=
  (w.map (fun a => F.generator a.1 a.2)).prod

theorem word_cons (a : Λ × t.compact) (w : List (Λ × t.compact)) :
    F.word (a::w) = F.generator a.1 a.2 * F.word w := by simp [word]

theorem word_star (w : List (Λ × t.compact)) :
    (F.word w).dagger = F.word (w.reverse.map (fun a => (F.dual a.1,a.2))) := by
  induction w with
  | nil =>
    apply Subtype.ext
    exact (F.word []).pair.unique (fun _ _ => rfl)
  | cons a w ih =>
    rw [word_cons,Ops.reverse,ih,F.generator_star]
    simp [word,List.prod_append]

def state (w : List (Λ × t.compact)) : H := ((F.word w).act s.Ω : H)

/-- Density in each energy norm, phrased directly on the algebraic span. -/
def EnergyCyclic : Prop :=
  ∀ (n : ℕ) (v : D) (ε : ℝ), 0 < ε →
    ∃ w : D, (w : H) ∈ Submodule.span ℂ (range F.state) ∧
      ‖(((1 : EndD) + s.energy)^n) (v-w)‖ < ε

theorem cyclic (h : F.EnergyCyclic) :
    Dense (Submodule.span ℂ (range F.state) : Set H) := by
  intro x
  refine closure_minimal ?_ isClosed_closure (s.dense x)
  intro v hv
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨u,hu,hεu⟩ := h 0 ⟨v,hv⟩ ε hε
  rw [pow_zero,Module.End.one_apply] at hεu
  exact ⟨u,hu,by rw [dist_eq_norm]; exact hεu⟩

theorem right_state {e : ℝ} (he : 0 ≤ e) (w : List (Λ × t.compact)) :
    s.right he (F.word w) s.Ω = F.state w := by
  change ((F.word w).act (s.cut.core he s.Ω) : H) = _
  rw [show s.cut.core he s.Ω = s.Ω from Subtype.ext (s.fix he)]
  rfl

theorem cyclic_right (h : F.EnergyCyclic) {e : ℝ} (he : 0 ≤ e) :
    Dense (Submodule.span ℂ (range (fun w => s.right he (F.word w) s.Ω)) : Set H) := by
  rw [funext (F.right_state he)]
  exact F.cyclic h

end Fields


/-! ## The equal-cutoff integral and its rectangular consequences -/

namespace Ops

omit [CompleteSpace H] in
theorem self_iff (A : Ops D) : A.dagger = A ↔ CoreAdjoint A.act A.act := by
  constructor
  · intro h
    simpa only [h] using A.pair
  · intro h
    exact Subtype.ext (A.pair.unique h)

def starRead : Ops D →ₗ[ℝ] Ops D where
  toFun u := u.dagger
  map_add' A B := by
    apply Subtype.ext
    apply (A+B).pair.unique
    intro x y
    change ⟪A.act x + B.act x,y⟫_ℂ = ⟪x,A.dagger.act y + B.dagger.act y⟫_ℂ
    rw [inner_add_left,inner_add_right,A.pair,B.pair]
  map_smul' c A := by
    apply Subtype.ext
    apply (c • A).pair.unique
    intro x y
    change ⟪c • A.act x,y⟫_ℂ = ⟪x,c • A.dagger.act y⟫_ℂ
    rw [← Complex.coe_smul c,← Complex.coe_smul c,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,A.pair]

end Ops

private theorem test_int {f : S} (hf : f ∈ t.compact) {W : X → H →L[ℂ] H}
    (hw : Continuous W) : Integrable (fun x => t.val f x • W x) := by
  exact ((t.smooth f).continuous.smul hw).integrable_of_hasCompactSupport
    (show HasCompactSupport (t.val f) from hf).smul_right

/-- One real field. Its point value is specified in each common energy
band. This predicate is proved below for the primitive generators and is
preserved by the real linear operations and distributional derivatives. -/
structure Represents (m : Motion s) (t : Tests S) (A : S → Ops D) (W : ℝ → H →L[ℂ] H) : Prop where
  symmetric : ∀ f ∈ t.compact, (Ops.starRead (D := D)) (A f) = A f
  test : ∀ b, ∀ hb : 0 < b, ∀ f ∈ t.compact,
    s.compress hb.le (A f) = ∫ x, t.val f x • (m.tr b).orbit (W b) x

theorem Fields.test (F : Fields m t Λ) (a : Λ) (b : ℝ) (hb : 0 < b)
    (f : S) (hf : f ∈ t.compact) :
    s.compress hb.le (F.read a f) =
      ∫ x, t.val f x • (m.tr b).orbit ((F.point a).block b) x := by
  have hi := test_int hf ((m.tr b).differentiable ((F.point a).block b)).continuous
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [F.read_eq a hf]
  change ⟪u,s.P b (F.smear a ⟨f,hf⟩ (s.cut.core hb.le v) : H)⟫_ℂ = _
  rw [← s.cut.hermitian b hb.le]
  change ⟪s.cut.core hb.le u,F.smear a ⟨f,hf⟩ (s.cut.core hb.le v)⟫_ℂ = _
  rw [F.weak,ContinuousLinearMap.integral_apply hi,← integral_inner (hi.apply_continuousLinearMap v)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    Translations.orbit, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left,(F.point a).matrix hb]
  have e₁ : s.cut.core hb.le (adj ((m.tr b).L x) u) = m.move x (s.cut.core hb.le u) :=
    Subtype.ext (m.left b hb x u)
  have e₂ : s.cut.core hb.le ((m.tr b).R x v) = m.move x (s.cut.core hb.le v) :=
    Subtype.ext (m.right b hb x v)
  rw [e₁,e₂]
theorem Fields.represents (F : Fields m t Λ) {a : Λ} (ha : F.dual a = a) :
    Represents m t (F.read a) (F.point a).block := by
  exact ⟨fun f hf => (F.dual_read a hf).trans (by rw [ha]),F.test a⟩

namespace Represents
variable {A B : S → Ops D} {W Z : ℝ → H →L[ℂ] H}
  (r : Represents m t A W) (u : Represents m t B Z)
include r

theorem post {d b : ℝ} (hd : 0 < d) (hdb : d ≤ b) (Q : Op)
    (hq : Q * s.P b = Q) {f : S} (hf : f ∈ t.compact) :
    (∫ x, t.val f x • m.sliceOrbit Q (s.P d) (W b) b x) = Q * s.right hd.le (A f) := by
  have hb := hd.trans_le hdb
  let L : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    ((ContinuousLinearMap.mul ℂ _).flip (s.P d)).comp (ContinuousLinearMap.mul ℂ _ Q)
  have h : L (s.compress hb.le (A f)) = Q * s.right hd.le (A f) := by
    change Q * (s.P b * s.right hb.le (A f)) * s.P d = _
    rw [← mul_assoc,hq,mul_assoc]
    congr 1
    ext v
    change ((A f).act (s.cut.core hb.le (s.P d v)) : H) = ((A f).act (s.cut.core hd.le v) : H)
    rw [show s.cut.core hb.le (s.P d v) = s.cut.core hd.le v from Subtype.ext (s.nest hd.le hdb v)]
  rw [← h,r.test _ hb f hf,← L.integral_comp_comm
    (test_int hf ((m.tr b).differentiable _).continuous)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Complex.coe_smul,← Complex.coe_smul,map_smul]
  change _ = _ • (Q * ((m.tr b).orbit (W b) x) * s.P d)
  simp only [Motion.sliceOrbit,Translations.orbit,mul_assoc]

theorem physical {d b : ℝ} (hd : 0 < d) (hdb : d ≤ b) (Q : Op)
    (hq : Q * s.P b = Q) {f : S} (hf : f ∈ t.compact) :
    let B := ∫ x, (t.val f x : ℂ) • m.sliceOrbit Q (s.P d) (W b) b x
    B = Q * s.right hd.le (A f) ∧ B = Q * s.rightStar hd.le (A f) := by
  have h : (A f).dagger = A f := r.symmetric f hf
  simp only [Complex.coe_smul,Sector.rightStar,h,and_self]
  exact r.post hd hdb Q hq hf

include u in
theorem add : Represents m t (fun f => A f + B f) (fun b => W b + Z b) := by
  refine ⟨fun f hf => by rw [map_add,r.symmetric _ hf,u.symmetric _ hf],?_⟩
  intro b hb f hf
  rw [map_add,r.test b hb f hf,u.test b hb f hf,← integral_add
    (test_int hf ((m.tr b).differentiable (W b)).continuous)
    (test_int hf ((m.tr b).differentiable (Z b)).continuous)]
  simp only [Translations.orbit, mul_add,add_mul,smul_add]

theorem smul (z : ℝ) : Represents m t (fun f => z • A f) (fun b => z • W b) := by
  refine ⟨fun f hf => by rw [map_smul,r.symmetric _ hf],?_⟩
  intro b hb f hf
  rw [map_smul,r.test b hb f hf,← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Translations.orbit,mul_smul_comm,smul_mul_assoc]
  exact smul_comm _ _ _

theorem neg : Represents m t (fun f => -A f) (fun b => -W b) := by
  have h (v : Ops D) : (-1:ℝ) • v = -v := neg_one_smul ℝ v
  simpa only [h,neg_one_smul] using r.smul (-1)

include u in
theorem sub : Represents m t (fun f => A f - B f) (fun b => W b - Z b) := by
  have h (v w : Ops D) : v - w = v + -w := sub_eq_add_neg v w
  simpa only [h,sub_eq_add_neg] using r.add u.neg

omit r in
theorem sum {ι : Type*} [Fintype ι] {A : ι → S → Ops D} {W : ι → ℝ → H →L[ℂ] H}
    (h : ∀ i, Represents m t (A i) (W i)) :
    Represents m t (fun f => ∑ i, A i f) (fun b => ∑ i, W i b) := by
  classical
  suffices ∀ l : Finset ι, Represents m t (fun f => ∑ i ∈ l, A i f)
      (fun b => ∑ i ∈ l, W i b) from this Finset.univ
  intro l
  induction l using Finset.induction with
  | empty => exact ⟨by simp,by simp [Translations.orbit]⟩
  | @insert i l hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Represents


/-! ## First derivatives from translations, with no field norm input -/

/-- The four translation generators on D. The bounded generators are
defined by the same cuts. The norm estimate is the spectral cone input. -/
structure Generators (m : Motion s) where
  π : I → Ops D
  time : π 0 = s.Hamiltonian
  hermitian : ∀ i, (π i).dagger = π i
  reduce : ∀ d, ∀ hd : 0 < d, ∀ i (v : D),
    s.P d ((π i).act v) = ((π i).act (s.cut.core hd.le v) : H)
  cone : ∀ d, ∀ hd : 0 < d, ∀ i, ‖s.right hd.le (π i)‖ ≤ d
  left : ∀ d, ∀ hd : 0 < d, ∀ i, HasLineDerivAt ℝ (m.tr d).L
    (Complex.I • s.right hd.le (π i)) 0 (basis i)
  right : ∀ d, ∀ hd : 0 < d, ∀ i, HasLineDerivAt ℝ (m.tr d).R
    (-Complex.I • s.right hd.le (π i)) 0 (basis i)

namespace Generators
variable (g : Generators m)

def omega (i : I) (b : ℝ) : Op :=
  if h : 0 < b then s.right h.le (g.π i) else 0

def partialBlock (i : I) (W : ℝ → H →L[ℂ] H) (b : ℝ) :=
  timeAction 1 (g.omega i b) (g.omega i b) (W b)

theorem partial_apply (i : I) (W : ℝ → H →L[ℂ] H) (b : ℝ) :
    g.partialBlock i W b = Complex.I • (g.omega i b * W b - W b * g.omega i b) := by
  unfold partialBlock timeAction
  rw [Complex.ofReal_one,mul_one]
  rfl

theorem direction (i : I) (W : ℝ → H →L[ℂ] H) {b : ℝ} (hb : 0 < b)
    (x : X) : HasLineDerivAt ℝ ((m.tr b).orbit (W b))
      ((m.tr b).orbit (g.partialBlock i W b) x) x (basis i) := by
  apply (m.tr b).direction
  have l := g.left b hb i
  have r := g.right b hb i
  rw [g.partial_apply,omega,dif_pos hb]
  unfold HasLineDerivAt at l r ⊢
  simpa only [Translations.orbit,zero_smul,add_zero,zero_add,(m.tr b).l0,(m.tr b).r0,
    mul_one,one_mul,smul_mul_assoc,mul_smul_comm,neg_smul,mul_neg,sub_eq_add_neg,
    smul_add,smul_neg,add_comm] using (l.mul_const (W b)).mul r

theorem bracket {d : ℝ} (hd : 0 < d) (i : I) (A : Ops D) :
    s.compress hd.le (g.π i * A - A * g.π i) =
      g.omega i d * s.compress hd.le A - s.compress hd.le A * g.omega i d := by
  rw [map_sub (s.compress hd.le) (g.π i * A) (A * g.π i),omega,dif_pos hd]
  have h (x : D) : s.cut.core hd.le (s.P d x) = s.cut.core hd.le x :=
    Subtype.ext (s.cut.idem d hd.le x)
  have u (x : H) : s.cut.core hd.le (s.right hd.le (g.π i) x) =
      (g.π i).act (s.cut.core hd.le x) := by
    apply Subtype.ext
    change s.P d ((g.π i).act (s.cut.core hd.le x)) = _
    rw [g.reduce d hd,show s.cut.core hd.le (s.cut.core hd.le x) = s.cut.core hd.le x
      from Subtype.ext (s.cut.core_fixed hd.le x)]
  ext x
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply]
  congr 1
  · change s.P d ((g.π i).act (A.act (s.cut.core hd.le x))) =
      ((g.π i).act (s.cut.core hd.le (s.P d (A.act (s.cut.core hd.le x)))) : H)
    rw [g.reduce d hd,h]
  · change s.P d (A.act ((g.π i).act (s.cut.core hd.le x))) =
      s.P d (A.act (s.cut.core hd.le (s.right hd.le (g.π i) x)))
    rw [u]

end Generators

private theorem integration (g : Generators m) (i : I) (W : ℝ → H →L[ℂ] H)
    {b : ℝ} (hb : 0 < b) {f : S} (hf : f ∈ t.compact) :
    (∫ x, t.val f x • (m.tr b).orbit (g.partialBlock i W b) x) =
      -∫ x, t.val (t.D i f) x • (m.tr b).orbit (W b) x := by
  have hd (x : X) : HasLineDerivAt ℝ (t.val f) (t.val (t.D i f) x) x (basis i) := by
    rw [t.deriv]
    exact ((t.smooth f).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (test_int (t.deriv_mem i hf) ((m.tr b).differentiable (W b)).continuous)
    (test_int hf ((m.tr b).differentiable (g.partialBlock i W b)).continuous)
    (test_int hf ((m.tr b).differentiable (W b)).continuous)
    hd (g.direction i W hb)
  exact h

theorem Represents.preDeriv {A : S → Ops D} {W : ℝ → H →L[ℂ] H}
    (r : Represents m t A W) (g : Generators m) (i : I) :
    Represents m t (fun f => A (t.D i f)) (fun b => -g.partialBlock i W b) := by
  refine ⟨fun f hf => r.symmetric _ (t.deriv_mem i hf),?_⟩
  intro b hb f hf
  have h := integration g i W hb hf
  rw [r.test b hb _ (t.deriv_mem i hf)]
  simpa only [Translations.orbit, mul_neg, neg_mul, smul_neg,integral_neg,neg_neg]
    using (congrArg Neg.neg h).symm


/-- The upstream Mollifier type permits a merely continuous kernel and
zero radii. To make a genuine smooth local insertion choose positive
radii and a smooth kernel. Neither depends on the external energies. -/
structure Packet where
  p : Mollifier
  smooth : ContDiff ℝ ∞ p.f
  pos : ∀ n, 0 < p.radius n

namespace Packet
variable (a : Packet) (t : Tests S)

def kernel (n : ℕ) (x : X) : ℝ :=
  ((a.p.radius n)^4)⁻¹ • a.p.f ((a.p.radius n)⁻¹ • x)

theorem compact (n : ℕ) : HasCompactSupport (a.kernel n) := by
  have h := a.p.supp.comp_homeomorph (Homeomorph.smulOfNeZero
    (a.p.radius n)⁻¹ (inv_ne_zero (a.pos n).ne') : X ≃ₜ X)
  exact h.comp_left (g := fun r : ℝ => ((a.p.radius n)^4)⁻¹ • r) (smul_zero _)

def probe (n : ℕ) : S :=
  (t.full (a.kernel n) ((a.smooth.comp (contDiff_const.smul contDiff_id)).const_smul _)
    (a.compact n)).choose

theorem evaluates (n : ℕ) : t.val (a.probe t n) = a.kernel n :=
  (t.full (a.kernel n) ((a.smooth.comp (contDiff_const.smul contDiff_id)).const_smul _)
    (a.compact n)).choose_spec

theorem valid (n : ℕ) : a.probe t n ∈ t.compact := by
  change HasCompactSupport (t.val _)
  rw [a.evaluates]
  exact a.compact n

theorem integrate (W : X → H →L[ℂ] H) (n : ℕ) :
    a.p.test W n = ∫ x, t.val (a.probe t n) x • W x := by
  have dim : Module.finrank ℝ X = 4 := by simp [X,Spacetime,Module.finrank_pi_fintype]
  have h := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y : X => a.p.f y • W (a.p.radius n • y)) (a.pos n).le
  rw [dim] at h
  simp only [smul_inv_smul₀ (a.pos n).ne'] at h
  rw [a.evaluates]
  unfold kernel
  simp only [smul_assoc,integral_smul,h,inv_smul_smul₀ (pow_ne_zero 4 (a.pos n).ne')]
  rfl

end Packet

namespace Represents
variable {A : S → Ops D} {W : ℝ → H →L[ℂ] H}
  (r : Represents m t A W) (a : Packet)
include r

theorem inserts {d b : ℝ} (hd : 0 < d) (hdb : d ≤ b) (Q : Op)
    (hq : Q * s.P b = Q) (n : ℕ) :
    let B := a.p.test (m.sliceOrbit Q (s.P d) (W b) b) n
    B = Q * s.right hd.le (A (a.probe t n)) ∧
    B = Q * s.rightStar hd.le (A (a.probe t n)) := by
  have h : (A (a.probe t n)).dagger = A (a.probe t n) := r.symmetric _ (a.valid t n)
  simp only [a.integrate t,Sector.rightStar,h,and_self]
  exact r.post hd hdb Q hq (a.valid t n)

theorem point_limit {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n => s.compress hd.le (A (a.probe t n))) atTop (𝓝 (W d)) := by
  have h := a.p.point ((m.tr d).differentiable (W d)).continuous ((m.tr d).bound (W d))
  rw [(m.tr d).origin] at h
  exact h.congr fun n => (a.integrate t _ n).trans (r.test d hd _ (a.valid t n)).symm

include a in
theorem restrict {d b : ℝ} (hd : 0 < d) (hdb : d ≤ b) :
    W d = (s.P d).comp ((W b).comp (s.P d)) := by
  have hb := hd.trans_le hdb
  have h := (tendsto_const_nhds (x := s.P d)).mul
    ((r.point_limit a hb).mul (tendsto_const_nhds (x := s.P d)))
  refine tendsto_nhds_unique (r.point_limit a hd) (h.congr fun n => ?_)
  have hq : s.P d * s.P b = s.P d := by
    ext v
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.mul_apply,← s.cut.hermitian d hd.le,← s.cut.hermitian b hb.le,
      s.nest hd.le hdb,s.cut.hermitian d hd.le]
  let L := A (a.probe t n)
  change s.P d * (s.P b * s.right hb.le L * s.P d) = s.P d * s.right hd.le L
  rw [← mul_assoc,← mul_assoc,hq,mul_assoc]
  congr 1
  ext v
  change (L.act (s.cut.core hb.le (s.P d v)) : H) = (L.act (s.cut.core hd.le v) : H)
  rw [show s.cut.core hb.le (s.P d v) = s.cut.core hd.le v from Subtype.ext (s.nest hd.le hdb v)]

end Represents


namespace Generators

variable (g : Generators m)

/-- Both factors of a scaled orbit have the prescribed time generator.
The product law moves the entire derivative to the origin. -/
theorem scaled {b : ℝ} (hb : 0 < b) (i : I) (R : ℝ) (y : X) :
    HasLineDerivAt ℝ (fun z : X => (m.tr b).L (R • z))
      ((Complex.I * (R:ℂ)) • (g.omega i b * (m.tr b).L (R • y))) y (basis i) ∧
    HasLineDerivAt ℝ (fun z : X => (m.tr b).R (R • z))
      (-(Complex.I * (R:ℂ)) • ((m.tr b).R (R • y) * g.omega i b)) y (basis i) := by
  have l := g.left b hb i
  have r := g.right b hb i
  unfold HasLineDerivAt at l r ⊢
  simp only [zero_add] at l r
  have hr : HasDerivAt (fun t : ℝ => R * t) R 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul R
  have l' := (show HasDerivAt (fun t : ℝ => (m.tr b).L (t • basis i))
      (Complex.I • s.right hb.le (g.π i)) (R * 0) by simpa using l).scomp (0:ℝ) hr
  have r' := (show HasDerivAt (fun t : ℝ => (m.tr b).R (t • basis i))
      (-Complex.I • s.right hb.le (g.π i)) (R * 0) by simpa using r).scomp (0:ℝ) hr
  have eq (t : ℝ) : R • (y + t • basis i) = (R*t) • basis i + R • y := by
    rw [smul_add,smul_smul,add_comm]
  simp only [eq,(m.tr b).mulL,(m.tr b).mulR,omega,dif_pos hb]
  constructor
  · simpa only [Function.comp_def,smul_mul_assoc,← Complex.coe_smul R,smul_smul,
      mul_comm (R:ℂ)] using l'.mul_const ((m.tr b).L (R • y))
  · simpa only [Function.comp_def,mul_smul_comm,← Complex.coe_smul R,smul_smul,
      mul_neg,neg_mul,mul_comm (R:ℂ)] using r'.const_mul ((m.tr b).R (R • y))

include g in
theorem timeLaw (b : ℝ) (hb : 0 < b) (R : ℝ) (_ : 0 < R) (y : X) :
    HasLineDerivAt ℝ (fun z : X => (m.tr b).L (R • z))
      ((Complex.I * (R:ℂ)) • (s.HP b * (m.tr b).L (R • y))) y (basis 0) ∧
    HasLineDerivAt ℝ (fun z : X => (m.tr b).R (R • z))
      (-(Complex.I * (R:ℂ)) • ((m.tr b).R (R • y) * s.HP b)) y (basis 0) := by
  simpa only [omega,dif_pos hb,g.time,Sector.HP,dif_pos hb.le] using g.scaled hb 0 R y

theorem orbit_diff (i : I) (W : ℝ → H →L[ℂ] H) {b : ℝ} (hb : 0 < b) (x : X) :
    (m.tr b).orbit (g.partialBlock i W b) x =
      timeAction 1 (g.omega i b) (g.omega i b) ((m.tr b).orbit (W b) x) := by
  apply (g.direction i W hb x).unique
  obtain ⟨l,r⟩ := g.scaled hb i 1 x
  simp only [one_smul,Complex.ofReal_one,mul_one] at l r
  unfold HasLineDerivAt at l r ⊢
  change HasDerivAt (fun z : ℝ => (m.tr b).L (x + z • basis i) * W b *
      (m.tr b).R (x + z • basis i))
    ((Complex.I * (↑(1:ℝ) : ℂ)) • (g.omega i b * (m.tr b).orbit (W b) x -
      (m.tr b).orbit (W b) x * g.omega i b)) _
  simpa only [Translations.orbit,zero_smul,add_zero,Complex.ofReal_one,mul_one,
    smul_mul_assoc,mul_smul_comm,neg_smul,mul_neg,sub_eq_add_neg,smul_add,smul_neg,
    mul_assoc,add_comm] using (l.mul_const (W b)).mul r

end Generators

theorem Represents.infinitesimal {A : S → Ops D} {W : ℝ → H →L[ℂ] H}
    (r : Represents m t A W) (g : Generators m) (a : Packet)
    {d : ℝ} (hd : 0 < d) (i : I) (n : ℕ) :
    a.p.test ((m.tr d).orbit (g.partialBlock i W d)) n =
      Complex.I • s.compress hd.le (g.π i * A (a.probe t n) - A (a.probe t n) * g.π i) := by
  rw [g.bracket hd, r.test _ hd _ (a.valid t n),a.integrate t]
  let L := timeAction 1 (g.omega i d) (g.omega i d)
  have eq (B : Op) : L B = Complex.I • (g.omega i d * B - B * g.omega i d) := by
    unfold L timeAction
    rw [Complex.ofReal_one,mul_one]
    rfl
  rw [← eq,← L.integral_comp_comm (test_int (a.valid t n) ((m.tr d).differentiable _).continuous)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Complex.coe_smul,← Complex.coe_smul,map_smul,g.orbit_diff i W hd]

/-- The polynomial order and coefficient may depend on the field.
No bound is uniform in a test or the number of factors. -/
def Growth (W : ℝ → H →L[ℂ] H) : Prop :=
  ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖W x‖ ≤ C * (1+x)^n

namespace Growth
variable {W V : ℝ → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem add (h : Growth W) (k : Growth V) : Growth (fun x => W x + V x) := by
  obtain ⟨n,C,hc,h⟩ := h
  obtain ⟨l,K,hk,k⟩ := k
  refine ⟨max n l,C+K,by positivity,fun x hx => ?_⟩
  rw [add_mul]
  have hu : 1 ≤ 1+x := by linarith
  exact (norm_add_le _ _).trans (add_le_add ((h x hx).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hu (le_max_left _ _)) hc)) ((k x hx).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (le_max_right _ _)) hk)))

omit [CompleteSpace H] in
theorem smul (h : Growth W) (z : ℝ) : Growth (fun b => z • W b) := by
  obtain ⟨n,C,hc,h⟩ := h
  refine ⟨n,‖z‖*C,by positivity,fun b hb => ?_⟩
  change ‖z • W b‖ ≤ _
  rw [norm_smul z (W b),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h b hb) (norm_nonneg _)

omit [CompleteSpace H] in
theorem neg (h : Growth W) : Growth (fun b => -W b) := by
  simpa using h.smul (-1)

omit [CompleteSpace H] in
theorem sub (h : Growth W) (k : Growth V) : Growth (fun b => W b - V b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

omit [CompleteSpace H] in
theorem sum {ι : Type*} [Fintype ι] {W : ι → ℝ → H →L[ℂ] H}
    (h : ∀ i, Growth (W i)) : Growth (fun b => ∑ i, W i b) := by
  classical
  suffices ∀ l : Finset ι, Growth (fun b => ∑ i ∈ l, W i b) from this Finset.univ
  intro l
  induction l using Finset.induction with
  | empty => exact ⟨0,0,le_rfl,by simp⟩
  | @insert i l hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem diff (h : Growth W) (g : Generators m) (i : I) : Growth (g.partialBlock i W) := by
  obtain ⟨n,C,hc,h⟩ := h
  refine ⟨n+1,2*C,by positivity,fun x hx => ?_⟩
  rw [g.partial_apply,norm_smul Complex.I (g.omega i x * W x - W x * g.omega i x),Complex.norm_I,one_mul,Generators.omega,dif_pos hx]
  have hu := (g.cone x hx i).trans (by linarith : x ≤ 1+x)
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hu (h x hx) (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul (h x hx) hu (norm_nonneg _) (by positivity)))).trans_eq ?_)
  rw [pow_succ]
  ring

omit [CompleteSpace H] in
theorem uniform {ι : Type*} [Fintype ι] [Nonempty ι] {W : ι → ℝ → H →L[ℂ] H}
    (h : ∀ i, Growth (W i)) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i x, 0 < x → ‖W i x‖ ≤ C * (1+x)^n := by
  unfold Growth at h
  choose n C hc h using h
  refine ⟨Finset.univ.sup' Finset.univ_nonempty n, ∑ i, C i, Finset.sum_nonneg (fun i _ => hc i),
    fun i x hx => (h i x hx).trans ?_⟩
  exact mul_le_mul
    (Finset.single_le_sum (f := C) (fun j _ => hc j) (Finset.mem_univ i))
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+x) (Finset.le_sup' n (Finset.mem_univ i)))
    (by positivity) (Finset.sum_nonneg (fun j _ => hc j))

end Growth

/-! ## Specialization to the Hook test algebra -/

def hookTests : Tests Hook.S where
  val := { toFun := Hook.S.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  smooth f := (show ↥Hook.smooth from f).property
  D := Hook.D
  deriv _ _ _ := rfl
  full f hf _ := ⟨Hook.mk f hf,rfl⟩

def Sector.external (s : Sector D) (d : ℝ) (hd : 0 < d) : Hook.External (Ops D) H where
  right := s.right hd.le
  rightStar := s.rightStar hd.le
  compress := s.compress hd.le
  product := s.product hd.le



/-- A label for each of the ordinary local fields. The tests are real
and the component labels for the stress and axial currents are fixed
points of the conjugation on labels. -/
structure Currents (F : Fields m hookTests Λ) where
  stress : I → I → Λ
  axial : I → Λ
  realT : ∀ j k, F.dual (stress j k) = stress j k
  realJ : ∀ j, F.dual (axial j) = axial j
  evenT : ∀ j k, F.parity (stress j k) = false
  evenJ : ∀ j, F.parity (axial j) = false

variable {F : Fields m hookTests Λ}

namespace Currents
variable (C : Currents F) (g : Generators m)

def T (j k : I) : Hook.Read (Ops D) := F.read (C.stress j k)
def J (j : I) : Hook.Read (Ops D) := F.read (C.axial j)

/-- One slot in the *unprojected* test. Projection is performed by the
actual Hook.field, including the trace subtraction. -/
def single (l : Hook.Index) (f : Hook.S) : Hook.Tensor :=
  fun i j k => if (i,j,k) = l then f else 0

private theorem splitTensor (f : Hook.Tensor) :
    f = ∑ l : Fin Hook.N, single (Hook.index l) (Hook.component f l) := by
  classical
  funext i j k
  simp only [Finset.sum_apply,single,Hook.component,Hook.index]
  let e := Fintype.equivFin Hook.Index
  rw [Finset.sum_eq_single (e (i,j,k))]
  · simp [e]
  · intro l _ hl
    exact if_neg (fun h => hl (e.symm_apply_eq.mp h.symm))
  · simp

private theorem add (f f' : Hook.Tensor) (c : ℝ) :
    Hook.field C.T C.J c (f+f') = Hook.field C.T C.J c f + Hook.field C.T C.J c f' := by
  have a (i j k : I) : Hook.alt (f+f') i j k = Hook.alt f i j k + Hook.alt f' i j k := by
    simp only [Hook.alt,Pi.add_apply,smul_sub,smul_add]
    abel
  have b (i : I) : Hook.tr (Hook.alt (f+f')) i =
      Hook.tr (Hook.alt f) i + Hook.tr (Hook.alt f') i := by
    simp only [Hook.tr,a,smul_add,Finset.sum_add_distrib]
  have p (i j k : I) : Hook.project (f+f') i j k =
      Hook.project f i j k + Hook.project f' i j k := by
    simp only [Hook.project,b,a,smul_add,smul_sub]
    abel
  simp only [Hook.field,p,map_add,Finset.sum_add_distrib,smul_add]
  abel

/-- Components to pass to the composition theorem. -/
def Z (c : ℝ) (l : Hook.Index) : Hook.Read (Ops D) where
  toFun f := Hook.field C.T C.J c (single l f)
  map_add' f h := by
    rw [show single l (f+h) = single l f + single l h by
      funext i j k; simp only [single,Pi.add_apply]; split <;> simp]
    exact C.add _ _ c
  map_smul' a f := by
    have u (i j k : I) : single l (a • f) i j k = a • single l f i j k := by
      unfold single; split <;> simp
    have v (i j k : I) : Hook.alt (single l (a • f)) i j k =
        a • Hook.alt (single l f) i j k := by
      rw [Hook.alt,u,u,← smul_sub,smul_comm]
      rfl
    have w (i : I) : Hook.tr (Hook.alt (single l (a • f))) i =
        a • Hook.tr (Hook.alt (single l f)) i := by
      simp only [Hook.tr,v,Finset.smul_sum,smul_comm a]
    have p (i j k : I) : Hook.project (single l (a • f)) i j k =
        a • Hook.project (single l f) i j k := by
      simp only [Hook.project,w,v,smul_add,smul_sub]
      module
    simp only [Hook.field,p,map_smul,← Finset.smul_sum, RingHom.id_apply]
    rw [smul_sub,smul_neg,smul_comm a c]

theorem project (c : ℝ) (f : Hook.Tensor) :
    Hook.field C.T C.J c f =
      ∑ l : Fin Hook.N, C.Z c (Hook.index l) (Hook.component f l) := by
  classical
  have h (L : Finset (Fin Hook.N)) :
      Hook.field C.T C.J c (∑ l ∈ L, single (Hook.index l) (Hook.component f l)) =
        ∑ l ∈ L, C.Z c (Hook.index l) (Hook.component f l) := by
    induction L using Finset.induction with
    | empty =>
      simp [Hook.field,Hook.project,Hook.tr,Hook.alt]
      apply Subtype.ext
      change -(0 : EndD) - 0 = 0
      simp
    | @insert l L hl ih =>
      rw [Finset.sum_insert hl,Finset.sum_insert hl,C.add,ih]
      rfl
  simpa only [← splitTensor f] using h Finset.univ

end Currents

/-- A component obtained from real linear combinations and distributional
derivatives. The witness is a *single* point family for all compact tests. -/
def RealComponent (m : Motion s) (A : Hook.S → Ops D) : Prop :=
  ∃ W, Represents m hookTests A W ∧ Growth W

namespace RealComponent
variable {A B : Hook.S → Ops D}

theorem of_label (F : Fields m hookTests Λ) {a : Λ} (ha : F.dual a = a) :
    RealComponent m (F.read a) :=
  ⟨_,F.represents ha,(F.point a).order,(F.point a).cost,(F.point a).nonneg,
    fun _ hx => (F.point a).bound hx⟩

theorem neg (h : RealComponent m A) : RealComponent m (fun f => -A f) := by
  obtain ⟨_,r,p⟩ := h
  exact ⟨_,r.neg,p.neg⟩

theorem smul (h : RealComponent m A) (c : ℝ) : RealComponent m (fun f => c • A f) := by
  obtain ⟨_,r,p⟩ := h
  exact ⟨_,r.smul c,p.smul c⟩

theorem sub (h : RealComponent m A) (k : RealComponent m B) :
    RealComponent m (fun f => A f - B f) := by
  obtain ⟨_,r,p⟩ := h
  obtain ⟨_,u,q⟩ := k
  exact ⟨_,r.sub u,p.sub q⟩

theorem sum {ι : Type*} [Fintype ι] {A : ι → Hook.S → Ops D}
    (h : ∀ i, RealComponent m (A i)) :
    RealComponent m (fun f => ∑ i, A i f) := by
  unfold RealComponent at h
  choose W r p using h
  exact ⟨_,Represents.sum r,Growth.sum p⟩

theorem preD (g : Generators m) (h : RealComponent m A) (i : I) :
    RealComponent m (fun f => A (Hook.D i f)) := by
  obtain ⟨_,r,p⟩ := h
  exact ⟨_,r.preDeriv g i,(p.diff g i).neg⟩

end RealComponent

namespace Currents

private theorem projected_single (l : Hook.Index) (i j k : I) :
    ∃ c : ℝ, ∀ f : Hook.S, Hook.project (single l f) i j k = c • f := by
  have u (x y z : I) : ∃ c : ℝ, ∀ f : Hook.S, single l f x y z = c • f := by
    by_cases h : (x,y,z) = l
    · exact ⟨1,by simp [single,h]⟩
    exact ⟨0,by simp [single,h]⟩
  choose a ha using u
  let b := fun x y z => (1/2:ℝ) * (a x y z - a y x z)
  have hb (x y z : I) (f : Hook.S) : Hook.alt (single l f) x y z = b x y z • f := by
    rw [Hook.alt,ha,ha,← sub_smul,smul_smul]
  let v := fun y => ∑ x, Hook.sg x * b x y x
  have hv (y : I) (f : Hook.S) : Hook.tr (Hook.alt (single l f)) y = v y • f := by
    simp only [Hook.tr,hb,v,smul_smul,Finset.sum_smul]
  refine ⟨b i j k - 1/3 * (b i j k + b j k i + b k i j) -
    1/3 * (Hook.g i k * v j - Hook.g j k * v i),?_⟩
  intro f
  simp only [Hook.project,hv,hb,sub_smul,add_smul,mul_smul]

variable (C : Currents F) (g : Generators m)

include g in
private theorem dual_component (i j : I) : RealComponent m (Hook.dual C.J i j) := by
  have h (r s : I) : RealComponent m (fun f => Hook.eps i j r s • C.J s (Hook.U r f)) := by
    have k : RealComponent m (C.J s) := RealComponent.of_label F (C.realJ s)
    have e (f : Hook.S) : C.J s (Hook.U r f) = Hook.sg r • C.J s (Hook.D r f) :=
      map_smul (C.J s) _ _
    simp_rw [e]
    exact ((k.preD g r).smul (Hook.sg r)).smul _
  have q := (RealComponent.sum (fun r => RealComponent.sum (h r))).neg
  simpa only [Hook.dual,LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.smul_apply] using q

include g in
theorem component (c : ℝ) (l : Hook.Index) : RealComponent m (C.Z c l) := by
  choose a ha using projected_single l
  have r (j k i : I) : RealComponent m (fun f =>
      C.T j k (Hook.D i (Hook.project (single l f) i j k))) := by
    have u : RealComponent m (C.T j k) := RealComponent.of_label F (C.realT j k)
    simp only [ha,map_smul]
    exact (u.preD g i).smul _
  have u (i j k : I) : RealComponent m (fun f =>
      Hook.dual C.J i j (Hook.D k (Hook.project (single l f) i j k))) := by
    simp only [ha,map_smul]
    exact ((C.dual_component g i j).preD g k).smul _
  have p := (RealComponent.sum fun j => RealComponent.sum fun k => RealComponent.sum (r j k)).neg
  have q := (RealComponent.sum fun i => RealComponent.sum fun j => RealComponent.sum (u i j)).smul c
  have e : (⇑(C.Z c l)) = (fun f =>
      -(∑ j, ∑ k, ∑ i, C.T j k (Hook.D i (Hook.project (single l f) i j k))) -
        c • (∑ i, ∑ j, ∑ k, Hook.dual C.J i j (Hook.D k (Hook.project (single l f) i j k)))) := by
    funext f
    change Hook.field C.T C.J c (single l f) = _
    simp only [Hook.field,map_sum]
  rw [e]
  exact p.sub q

end Currents


/-! ## The canonical family and the rectangular integral identities -/

namespace Currents
variable (C : Currents F) (g : Generators m)

/-- The classical choice at nonpositive energies is immaterial. On every
positive cut the family is forced by the actual weak reads. -/
def block (c : ℝ) (l : Hook.Index) : ℝ → H →L[ℂ] H := (C.component g c l).choose

theorem represents (c : ℝ) (l : Hook.Index) :
    Represents m hookTests (C.Z c l) (C.block g c l) :=
  (C.component g c l).choose_spec.1

theorem unique (c : ℝ) (l : Hook.Index) (a : Packet) {W : ℝ → H →L[ℂ] H}
    (other : Represents m hookTests (C.Z c l) W) {b : ℝ} (hb : 0 < b) :
    W b = C.block g c l b :=
  tendsto_nhds_unique (other.point_limit a hb) ((C.represents g c l).point_limit a hb)

theorem polynomial (c : ℝ) :
    ∃ (n : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ i b, 0 < b → ‖C.block g c i b‖ ≤ M * (1+b)^n :=
  Growth.uniform (W := C.block g c) fun i => (C.component g c i).choose_spec.2

def grad (c : ℝ) (l : I × Hook.Index) : ℝ → H →L[ℂ] H :=
  g.partialBlock l.1 (C.block g c l.2)

theorem derivative (c : ℝ) (b : ℝ) (hb : 0 < b) (i : I) (l : Hook.Index) :
    HasLineDerivAt ℝ ((m.tr b).orbit (C.block g c l b)) (C.grad g c (i,l) b) 0 (Hook.e i) := by
  have h := g.direction i (C.block g c l) hb 0
  rw [(m.tr b).origin] at h
  exact h

def obs (c : ℝ) (a : Packet) (i : Hook.Index) (n : ℕ) : Ops D :=
  C.Z c i (a.probe hookTests n)

private def column (s : Sector D) {d : ℝ} (hd : 0 < d) : Ops D →ₗ[ℝ] (H →L[ℂ] H) where
  toFun := s.right hd.le
  map_add' A B := by ext x; rfl
  map_smul' z A := by ext x; rfl

/-- The same integral for both legs, for every compact tensor and
every bounded postcomposition supported on the larger band. -/
theorem smears (c : ℝ) (d : ℝ) (hd : 0 < d) (b : ℝ) (hdb : d ≤ b)
    (Q : Op) (hq : Q * s.P b = Q) (f : Hook.Tensor) (hf : Hook.Compact f) :
    let E := fun i => m.sliceOrbit Q (s.P d) (C.block g c (Hook.index i) b) b
    Hook.physical f E = Q * (s.external d hd).right (Hook.field C.T C.J c f) ∧
    Hook.physical f E = Q * (s.external d hd).rightStar (Hook.field C.T C.J c f) := by
  have h (i : Fin Hook.N) := (C.represents g c (Hook.index i)).physical hd hdb Q hq
    (f := Hook.component f i) (hf _ _ _)
  dsimp only
  rw [C.project]
  constructor
  · change _ = Q * column s hd _
    rw [map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (h i).1
  · change _ = Q * column s hd ((Ops.starRead (D := D)) _)
    rw [map_sum,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (h i).2

theorem inserts (c : ℝ) (a : Packet) (d : ℝ) (hd : 0 < d) (b : ℝ) (hdb : d ≤ b)
    (Q : Op) (hq : Q * s.P b = Q) (l : Hook.Index) (n : ℕ) :
    let E := m.sliceOrbit Q (s.P d) (C.block g c l b) b
    a.p.test E n = Q * (s.external d hd).right (C.obs c a l n) ∧
    a.p.test E n = Q * (s.external d hd).rightStar (C.obs c a l n) :=
  (C.represents g c l).inserts a hd hdb Q hq n

theorem translates (c : ℝ) (a : Packet) (d : ℝ) (hd : 0 < d) (i : I)
    (l : Hook.Index) (n : ℕ) :
    a.p.test ((m.tr d).orbit (C.grad g c (i,l) d)) n =
      Complex.I • (s.external d hd).compress
        (g.π i * C.obs c a l n - C.obs c a l n * g.π i) :=
  (C.represents g c l).infinitesimal g a hd i n

end Currents

/-! ## Supports, locality and ordinary stress measurements -/

namespace Fields
variable (F : Fields m t Λ)

/-- Generators in an arbitrary spacetime region, including both members
of each conjugate pair. -/
def generators (O : Set X) : Set (Ops D) :=
  {A | ∃ (a : Λ) (f : t.compact), tsupport (t.val f) ⊆ O ∧ F.generator a f = A}

/-- The algebra of finite products on the smooth domain. -/
def localAlgebra (O : Set X) : Subalgebra ℝ (Ops D) := Algebra.adjoin ℝ (F.generators O)

theorem read_mem {O : Set X} (a : Λ) {f : S} (hf : f ∈ t.compact)
    (h : tsupport (t.val f) ⊆ O) : F.read a f ∈ F.localAlgebra O := by
  rw [F.read_eq a hf]
  exact Algebra.subset_adjoin ⟨a,⟨f,hf⟩,h,rfl⟩

theorem commute {O : Set X} {A B : Ops D} (ha : A ∈ F.localAlgebra O)
    (h : ∀ a (f : t.compact), tsupport (t.val f) ⊆ O → Commute B (F.generator a f)) :
    Commute B A := by
  have hsub : F.localAlgebra O ≤ Subalgebra.centralizer ℝ ({B} : Set (Ops D)) := by
    apply Algebra.adjoin_le
    rintro _ ⟨a,f,hf,rfl⟩
    apply (Subalgebra.mem_centralizer_iff ℝ).mpr
    rintro _ rfl
    exact h a f hf
  exact (Subalgebra.mem_centralizer_iff ℝ).mp (hsub ha) B rfl

theorem even_commute {O : Set X} {A : Ops D} (ha : A ∈ F.localAlgebra O)
    {a : Λ} (he : F.parity a = false) {f : S} (hf : f ∈ t.compact)
    (h : Apart (tsupport (t.val f)) O) : Commute (F.read a f) A := by
  rw [F.read_eq a hf]
  apply F.commute ha
  intro b g hg
  apply Subtype.ext
  have p := F.local_comm a b ⟨f,hf⟩ g (fun x hx y hy => h x hx y (hg hy))
  rw [he] at p
  simpa only [Bool.false_and,sign,Bool.false_eq_true,if_false,one_smul] using p

end Fields

def box (ρ : ℝ) : Set X := {x | Hook.InBox ρ x}

private theorem in_box {f : X → ℝ} (h : HasCompactSupport f) :
    ∃ r, 0 < r ∧ tsupport f ⊆ box r := by
  have hc : Continuous (fun x : X => |x 0| + ‖Hook.spatial x‖) :=
    (continuous_apply _).abs.add Hook.spatial.continuous.norm
  obtain ⟨b,hb⟩ := (show IsCompact (tsupport f) from h).bddAbove_image hc.continuousOn
  refine ⟨max 1 b,lt_of_lt_of_le one_pos (le_max_left _ _),fun x hx => ?_⟩
  have u : |x 0| + ‖Hook.spatial x‖ ≤ max 1 b :=
    (hb (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans u,
    (le_add_of_nonneg_left (abs_nonneg _)).trans u⟩

private theorem mono_box {ρ r : ℝ} (h : ρ ≤ r) : box ρ ⊆ box r :=
  fun _ hx => ⟨hx.1.trans h,hx.2.trans h⟩

theorem Fields.word_local (F : Fields m t Λ) (w : List (Λ × t.compact)) :
    ∃ ρ, 0 < ρ ∧ F.word w ∈ F.localAlgebra (box ρ) := by
  have mono {a b : ℝ} (h : a ≤ b) : F.localAlgebra (box a) ≤ F.localAlgebra (box b) := by
    apply Algebra.adjoin_mono
    rintro _ ⟨l,f,hf,rfl⟩
    exact ⟨l,f,hf.trans (mono_box h),rfl⟩
  induction w with
  | nil => exact ⟨1,one_pos,by simpa only [word,List.map_nil,List.prod_nil] using
      (F.localAlgebra (box 1)).one_mem⟩
  | cons a w ih =>
    obtain ⟨r,hr,h⟩ := ih
    obtain ⟨b,_,hb⟩ := in_box (f := t.val a.2) a.2.property
    refine ⟨max r b,hr.trans_le (le_max_left _ _),?_⟩
    rw [F.word_cons]
    exact (F.localAlgebra _).mul_mem
      (Algebra.subset_adjoin ⟨a.1,a.2,hb.trans (mono_box (le_max_right r b)),rfl⟩)
      (mono (le_max_left r b) h)


/-! ## Faithfulness and the derivative on the full domain -/

namespace Sector
variable (s : Sector D)

theorem scalar {d : ℝ} (hd : 0 ≤ d) (z : ℂ) (A : Ops D) :
    s.compress hd (z • A) = z • s.compress hd A := by
  ext v
  exact map_smul (s.P d) z (s.right hd A v)

/-- First hold the ket in a finite band and then use the adjoint on the
bra. No graph-boundedness of the uncut operator is used. -/
theorem detect {A : Ops D}
    (h : ∀ d, ∀ hd : 0 < d, s.compress hd.le A = 0) : A = 0 := by
  have high (d : ℝ) : ∀ᶠ n : ℕ in atTop, d < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop d)
  have zero (d : ℝ) (hd : 0 ≤ d) (v : H) : (A.act (s.cut.core hd v) : H) = 0 := by
    refine tendsto_nhds_unique (s.exhaust _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [high d] with n hn
    have hn' := hd.trans_lt hn
    have e := DFunLike.congr_fun (h _ hn') (s.P d v)
    change s.P n (A.act (s.cut.core hn'.le (s.P d v)) : H) = (0 : H) at e
    rw [show s.cut.core hn'.le (s.P d v) = s.cut.core hd v from
      Subtype.ext (s.nest hd hn.le v)] at e
    exact e.symm
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro u
  change ⟪A.act v,u⟫_ℂ = ⟪(0 : D),u⟫_ℂ
  rw [A.pair,inner_zero_left]
  have p := (s.exhaust v).inner (𝕜 := ℂ) (tendsto_const_nhds (x := (A.dagger.act u : H)))
  refine tendsto_nhds_unique p (tendsto_const_nhds.congr (fun n => ?_))
  rw [← inner_zero_left (𝕜 := ℂ) (u : H),← zero n (Nat.cast_nonneg n) v]
  exact A.pair _ _

theorem ext {A B : Ops D}
    (h : ∀ d, ∀ hd : 0 < d, s.compress hd.le A = s.compress hd.le B) : A = B := by
  apply sub_eq_zero.mp
  apply s.detect
  intro d hd
  rw [map_sub,h d hd,sub_self]

end Sector

/-- The distributional translation identity on the whole common domain.
The smearing field need not be real, even, or a current. -/
theorem Fields.translates (F : Fields m t Λ) (g : Generators m) (i : I) (a : Λ)
    {f : S} (hf : f ∈ t.compact) :
    Complex.I • (g.π i * F.read a f - F.read a f * g.π i) = -F.read a (t.D i f) := by
  apply s.ext
  intro d hd
  let W := (F.point a).block
  rw [s.scalar,g.bracket hd,F.test a d hd f hf,map_neg (s.compress hd.le) (F.read a (t.D i f)),
    F.test a d hd _ (t.deriv_mem i hf),
    ← integration g i W hd hf]
  let L := timeAction 1 (g.omega i d) (g.omega i d)
  have eq (B : Op) : L B = Complex.I • (g.omega i d * B - B * g.omega i d) := by
    unfold L timeAction
    rw [Complex.ofReal_one,mul_one]
    rfl
  rw [← eq,← L.integral_comp_comm (test_int hf ((m.tr d).differentiable _).continuous)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Complex.coe_smul,← Complex.coe_smul,map_smul,g.orbit_diff i W hd]

private theorem closed_box (r : ℝ) : IsClosed (box r) :=
  (isClosed_le (continuous_apply (0 : I)).abs continuous_const).inter
    (isClosed_le Hook.spatial.continuous.norm continuous_const)

theorem Packet.shrinking (a : Packet) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, tsupport (a.probe hookTests n).val ⊆ box r := by
  obtain ⟨b,_,hb⟩ := in_box a.p.supp
  have h : Tendsto (fun n => a.p.radius n * b) atTop (𝓝 0) := by
    simpa only [zero_mul] using a.p.shrink.mul_const b
  filter_upwards [h.eventually (gt_mem_nhds hr)] with n hn
  change tsupport (hookTests.val (a.probe hookTests n)) ⊆ _
  rw [a.evaluates]
  apply closure_minimal _ (closed_box r)
  intro x hx
  let y := (a.p.radius n)⁻¹ • x
  have hy : y ∈ Function.support a.p.f := by
    intro h0
    apply hx
    change ((a.p.radius n)^4)⁻¹ • a.p.f y = 0
    rw [show a.p.f y = 0 from h0,smul_zero]
  have k := hb (subset_closure hy)
  have e : x = a.p.radius n • y := (smul_inv_smul₀ (a.pos n).ne' x).symm
  rw [e]
  change |(a.p.radius n) * y 0| ≤ r ∧ ‖Hook.spatial (a.p.radius n • y)‖ ≤ r
  rw [abs_mul,abs_of_pos (a.pos n),map_smul,norm_smul,Real.norm_of_nonneg (a.pos n).le]
  exact ⟨(mul_le_mul_of_nonneg_left k.1 (a.pos n).le).trans hn.le,
    (mul_le_mul_of_nonneg_left k.2 (a.pos n).le).trans hn.le⟩

/-- Exact support control, also for tests obtained by differentiation. -/
def Supported (O : Set X) (f : Hook.S) :=
  f ∈ hookTests.compact ∧ tsupport f.val ⊆ O

namespace Supported
variable {O : Set X} {f : Hook.S}

theorem smul (h : Supported O f) (z : ℝ) : Supported O (z • f) := by
  refine ⟨hookTests.compact.smul_mem _ h.1,?_⟩
  exact (tsupport_smul_subset_right (fun _ : X => z) f.val).trans h.2

theorem derivative (h : Supported O f) (i : I) : Supported O (Hook.D i f) := by
  refine ⟨hookTests.deriv_mem i h.1,?_⟩
  refine Subset.trans ?_ h.2
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  apply hx
  change fderiv ℝ f.val x (Hook.e i) = 0
  rw [fderiv_of_not_mem_tsupport ℝ hn]
  rfl

end Supported

namespace Currents
variable (C : Currents F) (g : Generators m)

private theorem field_mem {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (V : Submodule ℝ Y)
    (T : I → I → Hook.Read Y) (J : I → Hook.Read Y) (c : ℝ) (p : Hook.Tensor)
    (hT : ∀ j k i, T j k (Hook.D i (Hook.project p i j k)) ∈ V)
    (hJ : ∀ i j k r q, J q (Hook.U r (Hook.D k (Hook.project p i j k))) ∈ V) :
    Hook.field T J c p ∈ V := by
  simp only [Hook.field,map_sum,Hook.dual,LinearMap.neg_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,LinearMap.smul_apply]
  exact V.sub_mem (V.neg_mem (V.sum_mem fun j _ => V.sum_mem fun k _ =>
    V.sum_mem fun i _ => hT j k i)) (V.smul_mem _ (V.sum_mem fun i _ =>
      V.sum_mem fun j _ => V.sum_mem fun k _ => V.neg_mem (V.sum_mem fun r _ =>
        V.sum_mem fun q _ => V.smul_mem _ (hJ i j k r q))))

/-- Differentiation in the Hook construction never enlarges the
support. This works for any open neighbourhood or closed box. -/
theorem component_local {O : Set X} {f : Hook.S} (hf : Supported O f) (c : ℝ)
    (l : Hook.Index) : C.Z c l f ∈ F.localAlgebra O := by
  have h (i j k : I) : Supported O (Hook.project (single l f) i j k) := by
    obtain ⟨b,hb⟩ := projected_single l i j k
    rw [hb]
    exact hf.smul b
  refine field_mem (Y := Ops D) (F.localAlgebra O).toSubmodule C.T C.J c (single l f) ?_ ?_
  · intro j k i
    have hh := (h i j k).derivative i
    exact F.read_mem (C.stress j k) hh.1 hh.2
  · intro i j k r q
    have hh := (((h i j k).derivative k).derivative r).smul (Hook.sg r)
    exact F.read_mem (C.axial q) hh.1 hh.2

theorem obs_local (c : ℝ) (a : Packet) (l : Hook.Index) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, C.obs c a l n ∈ F.localAlgebra (box r) := by
  filter_upwards [a.shrinking hr] with n hn
  exact C.component_local ⟨a.valid hookTests n,hn⟩ c l

theorem local_read {ρ : ℝ} {A : Ops D} (ha : A ∈ F.localAlgebra (box ρ)) {a : Λ}
    (he : F.parity a = false) :
    Hook.Local (Y := Ops D) ρ ((Hook.bracket A).comp (F.read a)) := by
  intro f hf h
  change F.read a f * A - A * F.read a f = 0
  have e := (F.even_commute ha he (f := f) hf (fun x hx y hy => h x hx y hy)).eq
  rw [e]
  exact sub_self (A * F.read a f)

/-- The unprojected stress Ward input, on individual compact smears
only. At each length choose one normalized time profile for the whole
inner box. No Hook projection, word or mollifier occurs in the input. -/
structure StressProbe (C : Currents F) (r : ℝ) where
  h : ℝ → ℝ
  smooth : ContDiff ℝ ∞ h
  support : Function.support h ⊆ Set.Icc (-r) r
  mass : (∫ t, h t) = 1
  f : Hook.S
  value : ∀ x, Hook.ev x f = h (x 0)
  compact : HasCompactSupport (Hook.χ r * f).val
  acts : ∀ j a (k : hookTests.compact), tsupport (hookTests.val k) ⊆ box (r/4) →
    Complex.I • (C.T j 0 (Hook.χ r * f) * F.generator a k -
      F.generator a k * C.T j 0 (Hook.χ r * f)) = -F.read a (Hook.D j k)

def StressLaw (C : Currents F) : Prop :=
  ∀ r, 0 < r → Nonempty (StressProbe C r)

/-- This output unfolds to the ordinary test used in Appendix E. -/
def Ordinary (C : Currents F) (g : Generators m) (A : Ops D) (r : ℝ) : Prop :=
  0 < r ∧ ∃ ρ, 2*ρ < r ∧
    (∀ j k, Hook.Local ρ ((Hook.bracket A).comp (C.T j k))) ∧
    (∀ j, Hook.Local ρ ((Hook.bracket A).comp (C.J j))) ∧
    Hook.Measured (fun j k => (Hook.bracket A).comp (C.T j k))
      (fun j => Hook.bracket A (g.π j)) r

variable {C g}

private theorem bracket_eq {R : Type*} [Ring R] (u v w : R) :
    Commute (u-v) w ↔ u*w-w*u = v*w-w*v := by
  change (u-v)*w = w*(u-v) ↔ _
  rw [sub_mul,mul_sub,sub_eq_sub_iff_sub_eq_sub]

theorem ordinary (g : Generators m) (h : C.StressLaw) {r : ℝ} (hr : 0 < r) {A : Ops D}
    (ha : A ∈ F.localAlgebra (box (r/4))) : C.Ordinary g A r := by
  obtain ⟨p⟩ := h r hr
  refine ⟨hr,r/4,by linarith,fun j k => local_read ha (C.evenT j k),
    fun j => local_read ha (C.evenJ j),p.h,p.f,p.smooth,p.support,p.mass,p.value,?_⟩
  intro j
  have z (a : Λ) (k : hookTests.compact) (hk : tsupport (hookTests.val k) ⊆ box (r/4)) :
      Commute (C.T j 0 (Hook.χ r * p.f) - g.π j) (F.generator a k) := by
    have b := F.translates g j a (f := k.val) k.property
    rw [F.read_eq a k.property] at b
    have e := congrArg (fun u : Ops D => (-Complex.I) • u) ((p.acts j a k hk).trans b.symm)
    simp only [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at e
    exact (bracket_eq _ _ _).mpr e
  exact (bracket_eq _ _ _).mp (F.commute ha z)

theorem word_ordinary (g : Generators m) (h : C.StressLaw) (w : List (Λ × hookTests.compact)) :
    ∃ r, C.Ordinary g (F.word w) r := by
  obtain ⟨ρ,hρ,hw⟩ := F.word_local w
  exact ⟨4*ρ,ordinary g h (by positivity) (by rwa [show 4*ρ/4 = ρ by ring])⟩

theorem obs_ordinary (g : Generators m) (h : C.StressLaw) (c : ℝ) (a : Packet) (l : Hook.Index) :
    ∀ᶠ n in atTop, C.Ordinary g (C.obs c a l n) 1 :=
  (C.obs_local c a l (by norm_num : 0 < (1:ℝ)/4)).mono fun _ hn => ordinary g h one_pos hn

theorem toWord (cons : Hook.Conserved C.T) {r : ℝ} {A : Ops D} (z : C.Ordinary g A r) :
    Hook.Word C.T C.J g.π A r := by
  obtain ⟨hr,_,hρ,t,j,p⟩ := z
  exact Hook.word_from_one hr hρ cons t j p

end Currents


/-! ## Direct consumption by the Appendix E interface

The ordinary stress input is confined to individual generators.
The infrared estimate, the transfer-shell construction, and the joint
spectral measure remain independent analytic inputs.
-/

namespace Currents
open Asymptotics
variable (C : Currents F) (g : Generators m)

theorem compose_smears (c : ℝ) :
    Compose.smears m.tr s.P (C.block g c) s.external C.T C.J c := C.smears g c

theorem compose_inserts (c : ℝ) (a : Packet) :
    Compose.inserts m.tr s.P (C.block g c) s.external a.p (C.obs c a) := C.inserts g c a

theorem compose_diff (c : ℝ) (a : Packet) :
    Compose.infinitesimal m.tr (C.grad g c) s.external g.π a.p (C.obs c a) :=
  fun d hd i l => Eventually.of_forall (C.translates g c a d hd i l)

theorem energy (s : Sector D) : Compose.Energy s.cut s.HP := fun _ hd => s.HP_apply hd.le

include g in
theorem time : Compose.timeLaw m.tr s.HP := g.timeLaw

theorem ward_family (c : ℝ) (a : Packet) (law : C.StressLaw) (cons : Hook.Conserved C.T)
    (small : magnitude (C.block g c) =o[𝓝[>] (0 : ℝ)] (fun t => t^5))
    {e₀ : ℝ} (cap : e₀ ≤ 1) :
    SmearedFamily (C.block g c) (C.grad g c) e₀ := by
  obtain ⟨_,_,_,poly⟩ := C.polynomial g c
  exact Compose.shrinking (energy s) s.dense (time g) cons (C.compose_smears g c)
    (C.compose_inserts g c a) (obs_ordinary g law c a) (C.compose_diff g c a) poly small cap

/-- Conditional interface only. In particular no conclusion about the
infrared behavior or the spectral measure is hidden in the definition
of a field or of a word. -/
theorem gap_of_shells (c : ℝ) (a : Packet) (law : C.StressLaw) (cons : Hook.Conserved C.T)
    (cyclic : F.EnergyCyclic) {e₀ : ℝ} (he₀ : 0 < e₀)
    (small : magnitude (C.block g c) =o[𝓝[>] (0 : ℝ)] (fun t => t^5))
    (shells : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, 0 < t → t ≤ e₀ → ∀ i,
      Nonempty (TensorBand (m.tr t) (C.block g c i t) (fun j => C.grad g c j t) t K))
    {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] (μ : H → Measure (ℝ × V))
    (spectral : ∀ d, 0 < d → ∀ v,
      (∫⁻ z in {z : ℝ × V | z.1 ≤ d}, ENNReal.ofReal z.1 ∂μ v) =
        ENNReal.ofReal (⟪v, s.HP d v⟫_ℂ).re)
    (future : ∀ z ∈ jointSupport μ, ‖z.2‖ ≤ z.1)
    (boost : ∀ z ∈ jointSupport μ, ∀ u : ℝ, 0 < u → ∃ q ∈ jointSupport μ,
      q.1 = (u * (z.1 - ‖z.2‖) + (z.1 + ‖z.2‖)/u)/2) :
    ∃ d : ℝ, 0 < d ∧ d ≤ e₀/4 ∧ (∀ i, C.block g c i (2*d) = 0) ∧ s.HP d = 0 ∧
      LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω : H)} : Set H) ∧
      ∀ z ∈ jointSupport μ, z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2 := by
  obtain ⟨_,_,_,poly⟩ := C.polynomial g c
  refine Compose.gap (energy s) s.dense (time g) cons (C.compose_smears g c)
    (C.compose_inserts g c a) (obs_ordinary g law c a) (C.compose_diff g c a)
    he₀ poly (fun i _ _ hx hxy => (C.represents g c i).restrict a hx hxy) small shells
    F.word s.Ω (word_ordinary g law) (fun _ hd => F.cyclic_right cyclic hd.le)
    ?_ ?_ (fun _ hd => s.fix hd.le) (fun _ hd => s.unique_low hd) μ spectral future boost
  · intro d hd
    rw [g.time]
    exact s.vac hd.le
  · intro d hd w
    rw [g.time]
    exact s.ham hd.le (F.word w)

end Currents

/-! ## The bounded algebra and affiliation

Use the reducing symmetries of the *closed* graphs. This construction
does not require a bounded local operator to preserve the smooth domain.
It does not infer strong spacelike commutation merely from identities
among unbounded products on the core.
-/

namespace Ops
variable (A : Ops D)

/-- A convenient presentation compatible with the graph of a smooth
endomorphism used in the bounded-operator argument. -/
def closedGraph : Submodule ℂ (H × H) :=
  (LinearMap.range (D.subtype.prod (D.subtype.comp A.act))).topologicalClosure

omit [CompleteSpace H] in
theorem closedGraph_eq (hd : Dense (D : Set H)) :
    A.closedGraph = A.unbounded.closure.graph := by
  rw [← (A.closable hd).graph_closure_eq_closure_graph]
  unfold closedGraph
  congr 1
  exact SetLike.coe_injective A.graph.symm

def Preserves (U V : Op) : Prop :=
  ∀ z ∈ A.closedGraph, (U z.1,V z.2) ∈ A.closedGraph

def Reduces (U V : Op) : Prop := A.Preserves U V ∧ A.Preserves (adj U) (adj V)

omit [CompleteSpace H] in
theorem preserves_of_core {U V : Op} (h : ∀ x : D, ∃ y : D,
    (y : H) = U x ∧ (A.act y : H) = V (A.act x)) : A.Preserves U V := by
  have c : IsClosed (A.closedGraph : Set (H × H)) := isClosed_closure
  refine closure_minimal ?_ (c.preimage (U.prodMap V).continuous)
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,he⟩ := h x
  exact subset_closure ⟨y,Prod.ext hy he⟩

end Ops

def Grading.twist (e : Grading s) (odd : Bool) : Op := if odd then -e.Γ else e.Γ

theorem Grading.twist_self (e : Grading s) (odd : Bool) :
    adj (e.twist odd) = e.twist odd := by
  cases odd <;> simp [Grading.twist,e.self]

private theorem adj_commute {U V : Op} (h : Commute U V) : Commute (adj U) (adj V) := by
  have p := congrArg adj h.symm.eq
  change adj (V.comp U) = adj (U.comp V) at p
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp] at p
  exact p

namespace Fields
variable (F : Fields m t Λ)

theorem graded_graph (a : Λ) (f : t.compact) :
    (F.generator a f).Reduces (F.grade.twist (F.parity a)) F.grade.Γ := by
  unfold Ops.Reduces
  rw [F.grade.twist_self,F.grade.self,and_self]
  apply Ops.preserves_of_core
  intro x
  refine ⟨sign (F.parity a) • F.grade.core x,?_,?_⟩
  · cases hp : F.parity a <;> simp [sign,Grading.twist,Grading.core]
  · have e := DFunLike.congr_fun (F.homogeneous a f) x
    change (F.smear a f (sign (F.parity a) • F.grade.core x) : H) = _
    rw [map_smul]
    exact congrArg (fun z : D => (z : H)) e.symm

/-- The common reducing operators of all the generating closed graphs. -/
def reducers (O : Set X) : Set (H →L[ℂ] H) :=
  {R | ∀ A ∈ F.generators O, A.Reduces R R}

/-- The algebra generated by the affiliated field closures. -/
def bounded (O : Set X) : Subalgebra ℂ (H →L[ℂ] H) := Subalgebra.centralizer ℂ (F.reducers O)

/-- The even local observations. -/
def observations (O : Set X) : Subalgebra ℂ (H →L[ℂ] H) :=
  F.bounded O ⊓ Subalgebra.centralizer ℂ ({F.grade.Γ} : Set (H →L[ℂ] H))

variable {F} {O W : Set X} {R B : H →L[ℂ] H}

theorem mem_bounded : B ∈ F.bounded O ↔ ∀ R ∈ F.reducers O, Commute R B := Iff.rfl

theorem mem_observations :
    B ∈ F.observations O ↔ B ∈ F.bounded O ∧ Commute F.grade.Γ B := by
  constructor
  · intro h
    exact ⟨h.1,(Subalgebra.mem_centralizer_iff ℂ).mp h.2 _ rfl⟩
  · rintro ⟨h,k⟩
    refine ⟨h,(Subalgebra.mem_centralizer_iff ℂ).mpr ?_⟩
    rintro _ rfl
    exact k

theorem reducers_adjoint (h : R ∈ F.reducers O) : adj R ∈ F.reducers O := by
  intro A hA
  exact ⟨(h A hA).2,by rw [ContinuousLinearMap.adjoint_adjoint]; exact (h A hA).1⟩

theorem bounded_adjoint (h : B ∈ F.bounded O) : adj B ∈ F.bounded O := by
  refine mem_bounded.mpr fun R hr => ?_
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    adj_commute (mem_bounded.mp h _ (reducers_adjoint hr))

theorem observations_adjoint (h : B ∈ F.observations O) : adj B ∈ F.observations O := by
  obtain ⟨h,k⟩ := mem_observations.mp h
  exact mem_observations.mpr ⟨bounded_adjoint h,by simpa only [F.grade.self] using adj_commute k⟩

theorem isotony (h : O ⊆ W) : F.bounded O ≤ F.bounded W := by
  apply Subalgebra.centralizer_le
  intro R hr A
  rintro ⟨a,f,hf,rfl⟩
  exact hr _ ⟨a,f,hf.trans h,rfl⟩

theorem observations_mono (h : O ⊆ W) : F.observations O ≤ F.observations W :=
  inf_le_inf (isotony h) le_rfl

theorem strong_closed {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → H →L[ℂ] H}
    (hu : ∀ i, u i ∈ F.bounded O) (h : ∀ x, Tendsto (fun i => u i x) l (𝓝 (B x))) :
    B ∈ F.bounded O := by
  refine mem_bounded.mpr fun R hr => ?_
  apply ContinuousLinearMap.ext
  intro x
  exact tendsto_nhds_unique ((R.continuous.tendsto _).comp (h x)) ((h (R x)).congr
    fun i => DFunLike.congr_fun (mem_bounded.mp (hu i) R hr).symm.eq x)

end Fields


namespace Ops
private abbrev Two (H : Type*) := WithLp 2 (H × H)
variable (A : Ops D)

/-- Orthogonality lives in the Hilbert sum. The closed graph itself
lives in the ordinary product used by partial linear maps. -/
private def liftGraph : Submodule ℂ (Two H) :=
  A.closedGraph.comap (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap.toLinearMap

omit [CompleteSpace H] in
private theorem lift_closed : IsClosed (A.liftGraph : Set (Two H)) :=
  (show IsClosed (A.closedGraph : Set (H × H)) from isClosed_closure).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).continuous

private def orthogonal : Two H →L[ℂ] Two H :=
  letI : CompleteSpace A.liftGraph := A.lift_closed.completeSpace_coe
  A.liftGraph.subtypeL.comp A.liftGraph.orthogonalProjection

private def graphProjection : (H × H) →L[ℂ] (H × H) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  e.toContinuousLinearMap.comp (A.orthogonal.comp e.symm.toContinuousLinearMap)

private theorem project_mem (z : H × H) : A.graphProjection z ∈ A.closedGraph := by
  letI : CompleteSpace A.liftGraph := A.lift_closed.completeSpace_coe
  exact (A.liftGraph.orthogonalProjection ((WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm z)).property

private theorem project_fix (z : H × H) (hz : z ∈ A.closedGraph) : A.graphProjection z = z := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  letI : CompleteSpace A.liftGraph := A.lift_closed.completeSpace_coe
  have h : e.symm z ∈ A.liftGraph := hz
  have q : A.orthogonal (e.symm z) = e.symm z := Submodule.orthogonalProjection_eq_self_iff.mpr h
  exact congrArg e q

private theorem project_pair (x y : H × H) :
    ⟪(A.graphProjection x).1,y.1⟫_ℂ + ⟪(A.graphProjection x).2,y.2⟫_ℂ =
      ⟪x.1,(A.graphProjection y).1⟫_ℂ + ⟪x.2,(A.graphProjection y).2⟫_ℂ := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  letI : CompleteSpace A.liftGraph := A.lift_closed.completeSpace_coe
  have hs : adj A.orthogonal = A.orthogonal :=
    (orthogonalProjection_isSelfAdjoint A.liftGraph).adjoint_eq
  have k := ContinuousLinearMap.adjoint_inner_right A.orthogonal (e.symm x) (e.symm y)
  rw [hs,WithLp.prod_inner_apply,WithLp.prod_inner_apply] at k
  exact k.symm

private theorem project_move {R S : H →L[ℂ] H} (h : A.Reduces R S) (z : H × H) :
    A.graphProjection (R z.1,S z.2) = (R (A.graphProjection z).1,S (A.graphProjection z).2) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  let K := A.liftGraph
  letI : CompleteSpace K := A.lift_closed.completeSpace_coe
  let P := K.subtypeL.comp K.orthogonalProjection
  have hp (w : Two H) : P w ∈ K := (K.orthogonalProjection w).property
  let B (U V : Op) := e.symm.toContinuousLinearMap.comp ((U.prodMap V).comp e.toContinuousLinearMap)
  have dual (x y : Two H) : ⟪B R S x,y⟫_ℂ = ⟪x,B (adj R) (adj S) y⟫_ℂ := by
    rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·) (ContinuousLinearMap.adjoint_inner_right R x.1 y.1).symm
      (ContinuousLinearMap.adjoint_inner_right S x.2 y.2).symm
  have inv (x : Two H) (hx : x ∈ K) : B R S x ∈ K := h.1 (e x) hx
  have inv' (x : Two H) (hx : x ∈ K) : B (adj R) (adj S) x ∈ K := h.2 (e x) hx
  have move (x : Two H) : P (B R S x) = B R S (P x) := by
    refine Submodule.eq_orthogonalProjection_of_mem_orthogonal (inv _ (hp x)) ?_
    rw [← map_sub,Submodule.mem_orthogonal']
    intro y hy
    rw [dual]
    exact (K.mem_orthogonal' _).mp (K.sub_orthogonalProjection_mem_orthogonal x)
      (B (adj R) (adj S) y) (inv' _ hy)
  exact congrArg e (move (e.symm z))

private def enter (i : Bool) : H →L[ℂ] (H × H) :=
  if i then ContinuousLinearMap.inr ℂ H H else ContinuousLinearMap.inl ℂ H H

private def readout (i : Bool) : (H × H) →L[ℂ] H :=
  if i then ContinuousLinearMap.snd ℂ H H else ContinuousLinearMap.fst ℂ H H

/-- Coordinates of the orthogonal projection onto the closed graph.
False denotes the input copy of H and true denotes the output copy. -/
def corner (i j : Bool) : Op := (readout i).comp (A.graphProjection.comp (enter j))

theorem corner_adjoint (i j : Bool) : adj (A.corner i j) = A.corner j i := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  have e := A.project_pair (enter j y) (enter i x)
  cases i <;> cases j <;>
    simpa only [enter,if_true,Bool.false_eq_true,if_false,ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply,inner_zero_right,inner_zero_left,zero_add,add_zero] using e

theorem move_corner {R S : H →L[ℂ] H} (h : A.Reduces R S) (i j : Bool) :
    (if i then S else R) * A.corner i j = A.corner i j * (if j then S else R) := by
  ext x
  have e := A.project_move h (enter j x)
  cases i
  · cases j <;> simp only [enter,if_true,Bool.false_eq_true,if_false,
      ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,map_zero] at e <;>
      exact congrArg Prod.fst e.symm
  · cases j <;> simp only [enter,if_true,Bool.false_eq_true,if_false,
      ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,map_zero] at e <;>
      exact congrArg Prod.snd e.symm

private theorem preserves_corners {R : Op} (h : ∀ i j, Commute R (A.corner i j)) :
    A.Preserves R R := by
  have move (j : Bool) (x : H) :
      A.graphProjection (enter j (R x)) = (R.prodMap R) (A.graphProjection (enter j x)) :=
    Prod.ext (DFunLike.congr_fun (h false j).symm.eq x) (DFunLike.congr_fun (h true j).symm.eq x)
  have split (x y : H) : A.graphProjection (x,y) =
      A.graphProjection (enter false x) + A.graphProjection (enter true y) := by
    rw [← map_add]
    simp [enter]
  rintro ⟨x,y⟩ hz
  have e : A.graphProjection (R x,R y) = (R x,R y) := by
    rw [split,move,move,← map_add,← split,A.project_fix _ hz]
    rfl
  have u := A.project_mem (R x,R y)
  rw [e] at u
  exact u

theorem reduces_iff {R : Op} : A.Reduces R R ↔ ∀ i j, Commute R (A.corner i j) := by
  constructor
  · intro h i j
    simpa only [ite_self] using A.move_corner h i j
  intro h
  exact ⟨A.preserves_corners h,A.preserves_corners (fun i j => by
    simpa only [A.corner_adjoint] using adj_commute (h j i))⟩

end Ops

namespace Fields
variable {F : Fields m t Λ} {O : Set X}

theorem corner_local {A : Ops D} (ha : A ∈ F.generators O) (i j : Bool) :
    A.corner i j ∈ F.bounded O :=
  mem_bounded.mpr fun _ hR => A.reduces_iff.mp (hR A ha) i j

/-- Every compact generator, including the conjugate ones, has its
actual closed graph reduced by the entire commutant. -/
theorem affiliated {A : Ops D} (ha : A ∈ F.generators O) {V : H →L[ℂ] H}
    (hv : ∀ B ∈ F.bounded O, Commute V B) : A.Reduces V V :=
  A.reduces_iff.mpr fun i j => hv _ (corner_local ha i j)


/-- The off-diagonal corners inherit the parity of the field. -/
def cornerParity (p i j : Bool) : Bool := p && (i != j)

theorem grade_corner (F : Fields m t Λ) (a : Λ) (f : t.compact) (i j : Bool) :
    F.grade.Γ * (F.generator a f).corner i j =
      sign (cornerParity (F.parity a) i j) • ((F.generator a f).corner i j * F.grade.Γ) := by
  have e := (F.generator a f).move_corner (F.graded_graph a f) i j
  cases hp : F.parity a <;> cases i <;> cases j <;>
    simp [hp,Grading.twist,sign,cornerParity] at e ⊢ <;> first | exact e | exact neg_eq_iff_eq_neg.mp e

/-- Pairwise strong graded locality at the level of the generators.
There are just four bounded coordinates per graph. This is an explicit
condition on the actual closures. Core commutation alone cannot replace
it in this argument. -/
def GraphLocal (F : Fields m t Λ) : Prop :=
  ∀ (a b : Λ) (f h : t.compact), Apart (tsupport (t.val f)) (tsupport (t.val h)) →
    ∀ i j k l : Bool,
      (F.generator a f).corner i j * (F.generator b h).corner k l =
        sign (cornerParity (F.parity a) i j && cornerParity (F.parity b) k l) •
          ((F.generator b h).corner k l * (F.generator a f).corner i j)

omit [CompleteSpace H] in
private theorem twist_commutes {Γ L R : Op} {p q : Bool}
    (hr : Γ * R = sign q • (R * Γ)) (hl : L * R = sign (p && q) • (R * L)) :
    Commute (if p then Γ * L else L) R := by
  cases p
  · simpa only [Bool.false_and,sign,Bool.false_eq_true,if_false,one_smul] using hl
  change Γ * L * R = R * (Γ * L)
  rw [mul_assoc,hl,mul_smul_comm,← mul_assoc Γ R,hr,smul_mul_assoc,smul_smul,mul_assoc]
  cases q <;> simp [sign]

/-- Strong commutation with every remote even bounded observation now
follows from the pairwise equations. No commutator involving a general
bounded observation is a hypothesis. -/
theorem strong_local (h : F.GraphLocal) (O W : Set X) (sep : Apart O W)
    (B : Op) (hb : B ∈ F.bounded O) (Y : Op) (hy : Y ∈ F.observations W) :
    Commute B Y := by
  obtain ⟨loc,even⟩ := mem_observations.mp hy
  have red : Y ∈ F.reducers O := by
    rintro _ ⟨a,f,hf,rfl⟩
    apply (F.generator a f).reduces_iff.mpr
    intro i j
    let C := (F.generator a f).corner i j
    let p := cornerParity (F.parity a) i j
    have hr : (if p then F.grade.Γ * C else C) ∈ F.reducers W := by
      rintro _ ⟨b,g,hg,rfl⟩
      apply (F.generator b g).reduces_iff.mpr
      intro k l
      exact twist_commutes (F.grade_corner b g k l)
        (h a b f g (fun x hx y hy => sep x (hf hx) y (hg hy)) i j k l)
    have hc := mem_bounded.mp loc _ hr
    split at hc
    · have e := even.mul_left hc
      rw [← mul_assoc,F.grade.square,one_mul] at e
      exact e.symm
    exact hc.symm
  exact (mem_bounded.mp hb _ red).symm

theorem commutant {V : H →L[ℂ] H} :
    V ∈ F.reducers O ↔ ∀ B ∈ F.bounded O, Commute V B :=
  ⟨fun h _ hb => mem_bounded.mp hb V h,fun h _ ha => affiliated ha h⟩

end Fields


/-! ## Uniformly defined regularizations and cyclicity -/

namespace Ops
variable (A : Ops D)

omit [CompleteSpace H] in
theorem on_graph (x : D) : ((x : H),(A.act x : H)) ∈ A.closedGraph :=
  subset_closure ⟨x,rfl⟩

omit [CompleteSpace H] in
theorem dual_on_graph (y : D) (u v : H) (h : (u,v) ∈ A.closedGraph) :
    ⟪(y : H),v⟫_ℂ = ⟪(A.dagger.act y : H),u⟫_ℂ := by
  have eq : LinearMap.range (D.subtype.prod (D.subtype.comp A.act)) = A.unbounded.graph :=
    SetLike.coe_injective A.graph.symm
  unfold closedGraph at h
  rw [eq] at h
  rw [← inner_conj_symm, A.graph_pair h, inner_conj_symm]

end Ops

namespace Fields
variable (F : Fields m t Λ)

/-- One bounded family in the same local algebra, approximating a smear
and its adjoint on every smooth vector with explicit graph errors. -/
theorem regularize {O : Set X} (a : Λ) (f : t.compact) (h : tsupport (t.val f) ⊆ O) :
    ∃ B : ℝ → H →L[ℂ] H, ∀ r : ℝ, 0 < r →
      B r ∈ F.bounded O ∧ ‖B r‖ ≤ r⁻¹ ∧
      F.grade.Γ * B r = B r * F.grade.twist (F.parity a) ∧
      B r * adj (B r) ∈ F.observations O ∧
      ∀ x : D, ‖B r x - (F.smear a f x : H)‖ ≤ r * ‖F.smear (F.dual a) f (F.smear a f x)‖ ∧
        ‖adj (B r) x - (F.smear (F.dual a) f x : H)‖ ≤ r * ‖F.smear a f (F.smear (F.dual a) f x)‖ := by
  let A := F.generator a f
  have hg : A ∈ F.generators O := ⟨a,f,h,rfl⟩
  obtain ⟨B,hB⟩ := D5.graph_regularization A.closedGraph isClosed_closure
  refine ⟨B,fun r hr => ?_⟩
  obtain ⟨hb,move,c,d⟩ := hB r hr
  have eq (U V : Op) (z : A.Reduces U V) : V * B r = B r * U :=
    move U V (fun x y hxy => z.1 (x,y) hxy) (fun x y hxy => z.2 (x,y) hxy)
  have loc : B r ∈ F.bounded O := mem_bounded.mpr fun R hR => eq R R (hR _ hg)
  have par := eq _ _ (F.graded_graph a f)
  refine ⟨loc,hb,par,mem_observations.mpr ⟨(F.bounded O).mul_mem loc (bounded_adjoint loc),?_⟩,?_⟩
  · have dual := congrArg adj par
    change adj (F.grade.Γ.comp (B r)) = adj ((B r).comp (F.grade.twist (F.parity a))) at dual
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
      F.grade.self,F.grade.twist_self] at dual
    change adj (B r) * F.grade.Γ = F.grade.twist (F.parity a) * adj (B r) at dual
    change F.grade.Γ * (B r * adj (B r)) = (B r * adj (B r)) * F.grade.Γ
    rw [← mul_assoc,par,mul_assoc,← dual,mul_assoc]
  intro x
  have hy := c _ _ _ (A.on_graph x) (A.dual_on_graph (A.act x))
  have hw := d _ _ _ (A.dual_on_graph x) (A.on_graph (A.dagger.act x))
  rw [show A.dagger = F.generator (F.dual a) f from F.generator_star a f] at hy hw
  exact ⟨hy,hw⟩

theorem invariant_of_bounded {K : Submodule ℂ H} (hc : IsClosed (K : Set H))
    {O : Set X} (hi : ∀ B ∈ F.bounded O, ∀ x ∈ K, B x ∈ K)
    (a : Λ) (f : t.compact) (h : tsupport (t.val f) ⊆ O) (x : D) (hx : (x : H) ∈ K) :
    (F.smear a f x : H) ∈ K := by
  obtain ⟨B,hB⟩ := F.regularize a f h
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have conv : Tendsto (fun r => B r x) (𝓝[>] (0:ℝ)) (𝓝 (F.smear a f x : H)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have idlim : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have lim := idlim.mul_const ‖F.smear (F.dual a) f (F.smear a f x)‖
    rw [zero_mul] at lim
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (pos.mono fun r hr => ((hB r hr).2.2.2.2 x).1) lim
  exact hc.mem_of_tendsto conv (pos.mono fun r hr => hi _ (hB r hr).1 x hx)

theorem cyclic_fields (h : F.EnergyCyclic) (K : Submodule ℂ H) (hc : IsClosed (K : Set H))
    (hΩ : (s.Ω : H) ∈ K)
    (hi : ∀ r, 0 < r → ∀ A ∈ F.generators (box r), ∀ x : D, (x : H) ∈ K → (A.act x : H) ∈ K) :
    K = ⊤ := by
  have hw (w : List (Λ × t.compact)) : F.state w ∈ K := by
    induction w with
    | nil => exact hΩ
    | cons a w ih =>
      obtain ⟨r,hr,hf⟩ := in_box (f := t.val a.2) a.2.property
      unfold state
      rw [F.word_cons]
      exact hi r hr _ ⟨a.1,a.2,hf,rfl⟩ ((F.word w).act s.Ω) ih
  have hs : Submodule.span ℂ (range F.state) ≤ K :=
    Submodule.span_le.mpr (by rintro _ ⟨w,rfl⟩; exact hw w)
  exact top_unique fun x _ => closure_minimal hs hc (F.cyclic h x)

/-- Here both parities are allowed, since an even algebra alone cannot
generate a nonzero odd sector from an even vacuum. -/
def boundedStates : Set H :=
  {v | ∃ (r : ℝ) (_ : 0 < r) (B : H →L[ℂ] H), B ∈ F.bounded (box r) ∧ B s.Ω = v}

theorem cyclic_bounded (h : F.EnergyCyclic) :
    Dense (Submodule.span ℂ F.boundedStates : Set H) := by
  let J := Submodule.span ℂ F.boundedStates
  let K := J.topologicalClosure
  have hc : IsClosed (K : Set H) := isClosed_closure
  have hΩ : (s.Ω : H) ∈ K := subset_closure (Submodule.subset_span
    (show (s.Ω : H) ∈ F.boundedStates from ⟨1,one_pos,1,(F.bounded _).one_mem,rfl⟩))
  have hi (r : ℝ) (hr : 0 < r) (B : Op) (hb : B ∈ F.bounded (box r)) :
      ∀ x ∈ K, B x ∈ K := by
    refine closure_minimal ?_ (hc.preimage B.continuous)
    have e : J ≤ K.comap B.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,hu,L,hl,rfl⟩
      have hs : B * L ∈ F.bounded (box (max r u)) :=
        (F.bounded _).mul_mem (isotony (mono_box (le_max_left r u)) hb)
          (isotony (mono_box (le_max_right r u)) hl)
      exact subset_closure (Submodule.subset_span (show B (L s.Ω) ∈ F.boundedStates from
        ⟨max r u,hr.trans_le (le_max_left _ _),B*L,hs,rfl⟩))
    exact e
  have eq := F.cyclic_fields h K hc hΩ (by
    rintro r hr _ ⟨a,f,hf,rfl⟩ x hx
    exact F.invariant_of_bounded hc (hi r hr) a f hf x hx)
  intro x
  change x ∈ K
  rw [eq]
  exact Submodule.mem_top

end Fields

/-! ## Two Weyl charges, with the conjugate relations derived on D -/

def Grading.parityOp (e : Grading s) : Ops D :=
  ⟨e.core,e.core,fun x y => by
    change ⟪e.Γ x,(y : H)⟫_ℂ = ⟪(x : H),e.Γ y⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right,e.self]⟩

theorem Grading.hermitian (e : Grading s) : e.parityOp.dagger = e.parityOp := by
  apply (Ops.self_iff _).mpr
  intro x y
  change ⟪e.Γ x,(y : H)⟫_ℂ = ⟪(x : H),e.Γ y⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right,e.self]

/-- Only the undotted charges are specified. Their mixed brackets use
the four generators already present in the translation action. -/
structure Charges (g : Generators m) (e : Grading s) where
  Q : Fin 2 → Ops D
  odd : ∀ i, e.parityOp * Q i + Q i * e.parityOp = 0
  mixed : ∀ i j, (Q i).act * (Q j).dagger.act + (Q j).dagger.act * (Q i).act =
    (2 : ℂ) • bispinor (fun k => (g.π k).act) i j
  qq : ∀ i j, Q i * Q j + Q j * Q i = 0
  comm : ∀ μ i, Commute (g.π μ) (Q i)

namespace Charges
variable {g : Generators m} {e : Grading s} (q : Charges g e)

omit [CompleteSpace H] in
private theorem reverse_zero {A B : Ops D} (h : A * B + B * A = 0) :
    B.dagger * A.dagger + A.dagger * B.dagger = 0 := by
  have k := congrArg (Ops.starRead (D := D)) h
  rw [map_add,map_zero] at k
  change (A*B).dagger + (B*A).dagger = 0 at k
  rw [Ops.reverse,Ops.reverse] at k
  exact k

theorem bar_odd (i : Fin 2) :
    e.parityOp * (q.Q i).dagger + (q.Q i).dagger * e.parityOp = 0 := by
  have h := reverse_zero (q.odd i)
  rw [e.hermitian] at h
  exact (add_comm _ _).trans h

theorem bar_comm (μ : I) (i : Fin 2) : Commute (g.π μ) (q.Q i).dagger := by
  have h := congrArg (fun A : Ops D => A.dagger) (q.comm μ i).symm.eq
  dsimp only at h
  rw [Ops.reverse,Ops.reverse,g.hermitian] at h
  exact h

def physical : Superalgebra D where
  dense := s.dense
  P μ := (g.π μ).act
  Q i := (q.Q i).act
  bar i := (q.Q i).dagger.act
  «adj» i := (q.Q i).pair
  mixed := q.mixed
  qq i j := congrArg Ops.act (q.qq i j)
  bb i j := congrArg Ops.act (reverse_zero (q.qq j i))
  commQ μ i := congrArg Ops.act (q.comm μ i).eq
  commBar μ i := congrArg Ops.act (q.bar_comm μ i).eq

theorem time : q.physical.P 0 = s.energy := by
  change (g.π 0).act = _
  rw [g.time]
  rfl

theorem cut : EnergyCut (q.physical.P 0) s.P := by rw [q.time]; exact s.cut

theorem vacuum (i : Fin 2) :
    (q.Q i).act s.Ω = 0 ∧ (q.Q i).dagger.act s.Ω = 0 :=
  q.physical.vacuum s.Ω (by rw [q.time,s.ground]) i

include q in
theorem positive (x : D) : 0 ≤ (⟪x,s.energy x⟫_ℂ).re := by
  rw [← q.time]
  exact q.physical.positive x

theorem bound {b : ℝ} (hb : 0 ≤ b) (i : Fin 2) :
    ‖s.right hb (q.Q i)‖ ≤ 2 * Real.sqrt b ∧
    ‖s.rightStar hb (q.Q i)‖ ≤ 2 * Real.sqrt b :=
  q.physical.op_norm q.cut hb i

theorem adjoint {b : ℝ} (hb : 0 ≤ b) (i : Fin 2) :
    adj (s.right hb (q.Q i)) = s.rightStar hb (q.Q i) :=
  q.physical.cut_adjoint q.cut hb i

end Charges


/-! ## Unit intervals in the same energy resolution

EnergyCut uses right-continuous cuts. We therefore use [0,1] followed
by (j,j+1], so a point mass at an integer is counted exactly once.
The estimates only use inclusion in the corresponding closed interval.
-/

namespace Sector
variable (s : Sector D)

/-- At the bottom, keep the entire zero-energy eigenspace. -/
def lower (j : ℕ) : Op := if j = 0 then 0 else s.P j

def panel (j : ℕ) : Op := s.P ((j:ℝ)+1) - s.lower j

theorem reverse_nest {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (v : H) :
    s.P a (s.P b v) = s.P a v := by
  apply ext_inner_left ℂ
  intro x
  rw [← s.cut.hermitian a ha,← s.cut.hermitian b (ha.trans hab),
    s.nest ha hab,s.cut.hermitian a ha]

theorem panel_high (j : ℕ) {t : ℝ} (h : (j:ℝ)+1 ≤ t) :
    s.P t * s.panel j = s.panel j ∧ s.panel j * s.P t = s.panel j := by
  have e : (j:ℝ) ≤ t := by linarith
  have u : s.P t * s.lower j = s.lower j ∧ s.lower j * s.P t = s.lower j := by
    unfold lower
    split
    · rw [mul_zero,zero_mul]; exact ⟨rfl,rfl⟩
    · exact ⟨ContinuousLinearMap.ext (s.nest (Nat.cast_nonneg _) e),
        ContinuousLinearMap.ext (s.reverse_nest (Nat.cast_nonneg _) e)⟩
  rw [panel,mul_sub,sub_mul,u.1,u.2]
  exact ⟨congrArg (· - s.lower j) (ContinuousLinearMap.ext (s.nest (by positivity) h)),
    congrArg (· - s.lower j) (ContinuousLinearMap.ext (s.reverse_nest (by positivity) h))⟩

theorem panel_low {j : ℕ} (hj : j ≠ 0) :
    s.P j * s.panel j = 0 ∧ s.panel j * s.P j = 0 := by
  have h : (j:ℝ) ≤ (j:ℝ)+1 := by linarith
  constructor <;> ext v <;>
    simp only [panel,lower,if_neg hj,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,map_sub,
      s.cut.idem j (Nat.cast_nonneg _),s.nest (Nat.cast_nonneg _) h,
      s.reverse_nest (Nat.cast_nonneg _) h,sub_self]

theorem panel_idem (j : ℕ) : s.panel j * s.panel j = s.panel j := by
  conv_lhs => lhs; unfold panel
  rw [sub_mul,(s.panel_high j le_rfl).1,lower]
  split
  · rw [zero_mul,sub_zero]
  · rename_i h
    rw [(s.panel_low h).1,sub_zero]

theorem panel_self (j : ℕ) : adj (s.panel j) = s.panel j := by
  have hs (e : ℝ) (he : 0 ≤ e) : adj (s.P e) = s.P e := by
    ext x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right,s.cut.hermitian e he]
  rw [panel,map_sub,hs _ (by positivity),lower]
  split
  · rw [map_zero]
  · rw [hs _ (by positivity)]

theorem panel_contract (j : ℕ) : ‖s.panel j‖ ≤ 1 := by
  have e : ‖adj (s.panel j) * s.panel j‖ = ‖s.panel j‖ * ‖s.panel j‖ :=
    ContinuousLinearMap.norm_adjoint_comp_self _
  rw [s.panel_self,s.panel_idem] at e
  nlinarith [sq_nonneg (‖s.panel j‖-1)]

theorem panel_core (j : ℕ) (v : H) : s.panel j v ∈ D := by
  rw [← DFunLike.congr_fun (s.panel_high j le_rfl).1 v]
  exact s.cut.domain _ (by positivity) _

theorem panels_sum (v : H) (n : ℕ) :
    ∑ k ∈ Finset.range n, s.panel k v = s.lower n v := by
  have e (k : ℕ) : s.panel k v = s.lower (k+1) v - s.lower k v := by
    simp only [panel,lower,Nat.succ_ne_zero,if_false,Nat.cast_add,Nat.cast_one,
      ContinuousLinearMap.sub_apply]
  simp_rw [e]
  rw [Finset.sum_range_sub (fun k => s.lower k v)]
  simp [lower]

theorem panels_limit (v : H) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, s.panel k v) atTop (𝓝 v) := by
  refine (s.exhaust v).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [s.panels_sum,lower,if_neg hn.ne']


theorem rapid (p : ℕ) (u : D) :
    BddAbove (Set.range fun j : ℕ => (1+(j:ℝ))^p * ‖s.panel j u‖) := by
  let B := ‖(s.energy^p) u‖
  have hb : 0 ≤ B := norm_nonneg _
  refine ⟨‖u‖ + 2^p * (B+B),?_⟩
  rintro _ ⟨j,rfl⟩
  by_cases hj : j = 0
  · subst j
    simp only [Nat.cast_zero,add_zero,one_pow,one_mul]
    exact ((s.panel 0).le_of_opNorm_le (s.panel_contract 0) (u : H)).trans (by
      rw [one_mul,Submodule.norm_coe]
      exact le_add_of_nonneg_right (by positivity))
  have hu : ‖s.panel j u‖ ≤ ‖(u : H) - s.P j u‖ := by
    have e := (s.P ((j:ℝ)+1)).le_of_opNorm_le (s.cut.contract _ (by positivity))
      ((u : H) - s.P j u)
    rw [map_sub,s.nest (Nat.cast_nonneg _) (by linarith : (j:ℝ) ≤ (j:ℝ)+1) _,one_mul] at e
    rw [panel,lower,if_neg hj,ContinuousLinearMap.sub_apply]
    exact e
  have lo := (s.cut.high_powers (Nat.cast_nonneg (α := ℝ) j) u p).trans (norm_sub_le _ _)
  have h₁ : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have h₂ : (j:ℝ)^p * ‖s.panel j u‖ ≤ B+B :=
    (mul_le_mul_of_nonneg_left hu (by positivity)).trans (lo.trans
      (add_le_add le_rfl (s.cut.core_contract (Nat.cast_nonneg j) _)))
  refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
  calc
    _ ≤ (2*(j:ℝ))^p * ‖s.panel j u‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) p) (norm_nonneg _)
    _ ≤ _ := by rw [mul_pow,mul_assoc]; exact mul_le_mul_of_nonneg_left h₂ (by positivity)

/-- The official energy decomposition, on exactly the original core. -/
def pieces : EnergyPieces D H where
  piece j := (s.panel j).toLinearMap.comp D.subtype
  sep u h := by
    apply Subtype.ext
    refine tendsto_nhds_unique (s.panels_limit u)
      (tendsto_const_nhds.congr (fun n => ?_))
    exact (Finset.sum_eq_zero fun k _ => h k).symm
  rapid := s.rapid

theorem pieces_read (u : D) (n : ℕ) :
    s.pieces.read n u = s.lower n u := by
  rw [EnergyPieces.read,LinearMap.sum_apply]
  exact s.panels_sum u n

def input {e : ℝ} (he : 0 ≤ e) {n : ℕ} (hn : 0 < n) (hen : e ≤ n) :
    EnergyInput s.pieces n where
  includeBand := s.cut.core he
  outside j hj v := by
    have h : e ≤ (j:ℝ) := hen.trans (Nat.cast_le.mpr hj)
    change s.panel j (s.P e v) = 0
    rw [panel,lower,if_neg (hn.trans_le hj).ne',ContinuousLinearMap.sub_apply,
      s.nest he (by linarith : e ≤ (j:ℝ)+1),s.nest he h,sub_self]
  contract j v := by
    have k := (s.panel j).le_of_opNorm_le (s.panel_contract j) (s.P e v)
    rw [one_mul] at k
    exact k.trans (s.cut.core_contract he v)

end Sector


omit [CompleteSpace H] in
/-- A polarization argument entirely on an invariant submodule. The
submodule may be incomplete in its inherited norm. -/
private theorem norm_from_form (T : EndD) (V : Submodule ℂ D) (hs : CoreAdjoint T T)
    (hi : ∀ x ∈ V, T x ∈ V) {M : ℝ} (hm : 0 < M)
    (h : ∀ x ∈ V, -M * ‖x‖^2 ≤ (⟪x,T x⟫_ℂ).re ∧ (⟪x,T x⟫_ℂ).re ≤ M * ‖x‖^2)
    (x : D) (hx : x ∈ V) : ‖T x‖^2 ≤ M^2 * ‖x‖^2 := by
  let y := (M:ℂ) • x
  have hy : y ∈ V := V.smul_mem _ hx
  have hw := hi x hx
  have a := (h _ (V.add_mem hy hw)).2
  have b := (h _ (V.sub_mem hy hw)).1
  have c : (⟪y,T (T x)⟫_ℂ).re = M * ‖T x‖^2 := by
    rw [← hs]
    unfold y
    rw [map_smul,inner_smul_left,Complex.conj_ofReal,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact congrArg (M * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  have d : (⟪T x,T y⟫_ℂ).re = M * ‖T x‖^2 := by
    unfold y
    rw [map_smul,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    exact congrArg (M * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  have e : ‖y‖ = M * ‖x‖ := by
    unfold y
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hm.le]
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,Complex.add_re,
    Complex.add_re,Complex.add_re,c,d,norm_add_sq (𝕜 := ℂ),e] at a
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,Complex.sub_re,
    Complex.sub_re,Complex.sub_re,c,d,norm_sub_sq (𝕜 := ℂ),e] at b
  apply le_of_mul_le_mul_left _ hm
  linarith only [a,b]

namespace Sector
variable (s : Sector D)

def shell (j : ℕ) : Submodule ℂ D :=
  LinearMap.ker ((s.panel j).toLinearMap.comp D.subtype - D.subtype)

theorem in_shell {j : ℕ} {x : D} : x ∈ s.shell j ↔ s.panel j x = (x : H) :=
  LinearMap.mem_ker.trans sub_eq_zero

theorem shell_energy (j : ℕ) (x : D) (hx : x ∈ s.shell j) : s.energy x ∈ s.shell j := by
  have h := s.in_shell.mp hx
  rw [s.in_shell]
  rw [panel,lower] at h ⊢
  split at h
  · rename_i hj
    rw [if_pos hj,sub_zero,s.cut.reduce _ (by positivity),
      show (⟨_,s.cut.domain ((j:ℝ)+1) (by positivity) x⟩ : D) = x from
        Subtype.ext (by simpa only [sub_zero] using h)]
  · rename_i hj
    rw [if_neg hj,ContinuousLinearMap.sub_apply,s.cut.reduce _ (by positivity),
      s.cut.reduce _ (Nat.cast_nonneg _)]
    let x₁ := s.cut.core (by positivity : 0 ≤ (j:ℝ)+1) x
    let x₂ := s.cut.core (Nat.cast_nonneg (α := ℝ) j) x
    have e : x₁ - x₂ = x := Subtype.ext h
    change ((s.energy x₁ - s.energy x₂ : D) : H) = _
    rw [← map_sub,e]


theorem shell_bounds (j : ℕ) (x : D) (hx : x ∈ s.shell j) :
    (j:ℝ) * ‖x‖ ≤ ‖s.energy x‖ ∧ ‖s.energy x‖ ≤ ((j:ℝ)+1) * ‖x‖ := by
  have e := s.in_shell.mp hx
  constructor
  · by_cases hj : j = 0
    · simp [hj]
    have h (y : D) (hy : y ∈ s.shell j) : s.P j y = 0 := by
      rw [← s.in_shell.mp hy,← ContinuousLinearMap.mul_apply,(s.panel_low hj).1]
      rfl
    have h' := s.cut.high j (Nat.cast_nonneg _) x
    rw [h x hx,h _ (s.shell_energy j x hx),sub_zero,sub_zero] at h'
    exact h'
  · apply s.cut.low _ (by positivity) x
    rw [← e,← ContinuousLinearMap.mul_apply,(s.panel_high j le_rfl).1]

def center (a : ℝ) : EndD := s.energy - (a:ℂ) • (1 : EndD)

theorem center_form (a : ℝ) (x : D) :
    (⟪x,s.center a x⟫_ℂ).re = (⟪x,s.energy x⟫_ℂ).re - a * ‖x‖^2 := by
  rw [center,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,inner_sub_right,
    inner_smul_right,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  exact congrArg (fun z => (⟪x,s.energy x⟫_ℂ).re - a*z)
    (inner_self_eq_norm_sq (𝕜 := ℂ) _)

theorem center_squared (a : ℝ) (x : D) :
    ‖s.center a x‖^2 =
      ‖s.energy x‖^2 - 2*a*(⟪x,s.energy x⟫_ℂ).re + a^2*‖x‖^2 := by
  rw [center,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
    norm_sub_sq (𝕜 := ℂ),inner_smul_right,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]
  have e : (⟪s.energy x,x⟫_ℂ).re = (⟪x,s.energy x⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  change ‖s.energy x‖^2 - 2 * ((a:ℂ)*⟪s.energy x,x⟫_ℂ).re + a^2 * ‖x‖^2 =
    ‖s.energy x‖^2 - 2*a*(⟪x,s.energy x⟫_ℂ).re + a^2*‖x‖^2
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,e]
  ring

private theorem center_bound (j : ℕ) {l : ℝ} (hl : l < j + 1)
    (h : ∀ x ∈ s.shell j, l * ‖x‖^2 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (x : D) (hx : x ∈ s.shell j) :
    ‖s.center ((l+(j:ℝ)+1)/2) x‖^2 ≤ (((j:ℝ)+1-l)/2)^2 * ‖x‖^2 := by
  let a := (l+(j:ℝ)+1)/2
  have sym : CoreAdjoint (s.center a) (s.center a) := by
    apply s.symmetry.sub
    intro u v
    rw [LinearMap.smul_apply,LinearMap.smul_apply,Module.End.one_apply,Module.End.one_apply,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  have hi (y : D) (hy : y ∈ s.shell j) : s.center a y ∈ s.shell j :=
    (s.shell j).sub_mem (s.shell_energy j y hy) ((s.shell j).smul_mem _ hy)
  refine norm_from_form _ _ sym hi (by linarith) ?_ x hx
  intro y hy
  have hu := ((Complex.re_le_norm _).trans (norm_inner_le_norm y (s.energy y))).trans
    (mul_le_mul_of_nonneg_left (s.shell_bounds j y hy).2 (norm_nonneg _))
  rw [s.center_form]
  unfold a
  constructor <;> linarith only [h y hy,hu]


/-- Convert the lower norm estimate in EnergyCut into a lower bound
on the quadratic form. Starting at zero, the polarization estimate
improves a bound l to (j+l)/2 for j ≥ 1. -/
theorem shell_lower (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (j : ℕ) (x : D) (hx : x ∈ s.shell j) : (j:ℝ) * ‖x‖^2 ≤ (⟪x,s.energy x⟫_ℂ).re := by
  by_cases hj : j = 0
  · simpa only [hj,Nat.cast_zero,zero_mul] using pos x
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  let L (n : ℕ) := (j:ℝ) * (1 - (1/2:ℝ)^n)
  have hl (n : ℕ) : 0 ≤ L n ∧ L n ≤ j := by
    have h : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h),
      mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ (by positivity))⟩
  have step (n : ℕ) : ∀ y ∈ s.shell j,
      L n * ‖y‖^2 ≤ (⟪y,s.energy y⟫_ℂ).re := by
    induction n with
    | zero => intro y _; simpa [L] using pos y
    | succ n ih =>
      intro y hy
      obtain ⟨lo,hi⟩ := hl n
      have p := s.center_bound j (by linarith : L n < j+1) ih y hy
      rw [s.center_squared] at p
      have q := pow_le_pow_left₀ (by positivity) (s.shell_bounds j y hy).1 2
      have a : ((L n + (j:ℝ) + 1) * L (n+1)) ≤ (j:ℝ)^2 + L n * (j+1) := by
        rw [show L (n+1) = (j+L n)/2 by unfold L; rw [pow_succ]; ring]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (by linarith : 0 ≤ j + L n - 1)]
      apply le_of_mul_le_mul_left _ (by positivity : 0 < L n + (j:ℝ) + 1)
      linarith only [p,q,mul_le_mul_of_nonneg_right a (sq_nonneg ‖y‖)]
  have ht : Tendsto L atTop (𝓝 (j:ℝ)) := by
    simpa only [sub_zero,mul_one] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_sub
        (1:ℝ)).const_mul (j:ℝ)
  exact le_of_tendsto (ht.mul_const _) (Eventually.of_forall fun n => step n x hx)

def flow (j : ℕ) : Op :=
  (↑((j:ℝ)+1/2) : ℂ) • (1 : Op) +
    (s.HP ((j:ℝ)+1) * s.panel j - (↑((j:ℝ)+1/2) : ℂ) • s.panel j)

theorem unit_interval (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re) (j : ℕ) :
    UnitInterval (s.flow j) j := by
  rw [UnitInterval,flow,add_sub_cancel_left]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  let y : D := ⟨s.panel j v,s.panel_core j v⟩
  have hy : y ∈ s.shell j := s.in_shell.mpr (DFunLike.congr_fun (s.panel_idem j) v)
  have q := s.center_bound j (by linarith : (j:ℝ) < j+1) (s.shell_lower pos j) y hy
  rw [show ((j:ℝ)+j+1)/2 = j+1/2 by ring,show ((j:ℝ)+1-j)/2 = 1/2 by ring,← mul_pow] at q
  have h : ‖s.center (j+1/2) y‖ ≤ (1/2) * ‖y‖ :=
    le_of_sq_le_sq q (by positivity)
  have e := (s.panel j).le_of_opNorm_le (s.panel_contract j) v
  rw [one_mul] at e
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,s.HP_apply (by positivity),
    show s.cut.core (by positivity : 0 ≤ (j:ℝ)+1) (s.panel j v) = y from
      Subtype.ext (DFunLike.congr_fun (s.panel_high j le_rfl).1 v)]
  exact h.trans (mul_le_mul_of_nonneg_left e (by positivity))

end Sector


namespace Sector
variable (s : Sector D)

theorem panel_reduce (j : ℕ) (x : D) :
    s.panel j (s.energy x) = (s.energy ⟨s.panel j x,s.panel_core j x⟩ : H) := by
  by_cases hj : j = 0
  · have e : s.panel j = s.P ((j:ℝ)+1) := by rw [panel,lower,if_pos hj,sub_zero]
    have z : (⟨s.panel j x,s.panel_core j x⟩ : D) =
        s.cut.core (by positivity : 0 ≤ (j:ℝ)+1) x := Subtype.ext (DFunLike.congr_fun e (x : H))
    rw [z,e]
    exact s.cut.reduce _ (by positivity) x
  have h : (⟨s.panel j x,s.panel_core j x⟩ : D) =
      s.cut.core (by positivity : 0 ≤ (j:ℝ)+1) x - s.cut.core (Nat.cast_nonneg (α := ℝ) j) x := by
    apply Subtype.ext
    change s.panel j x = _
    rw [panel,lower,if_neg hj]
    rfl
  rw [h,map_sub,panel,lower,if_neg hj,ContinuousLinearMap.sub_apply,
    s.cut.reduce _ (by positivity),s.cut.reduce _ (Nat.cast_nonneg _)]
  rfl

theorem panel_generator (j : ℕ) {d : ℝ} (h : (j:ℝ)+1 ≤ d) :
    s.flow j * s.panel j = s.panel j * s.HP d ∧
    s.panel j * s.flow j = s.HP d * s.panel j := by
  have hd : 0 ≤ d := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have col {t : ℝ} (ht : (j:ℝ)+1 ≤ t) (x : H) :
      (s.HP t * s.panel j) x = (s.energy ⟨s.panel j x,s.panel_core j x⟩ : H) := by
    rw [ContinuousLinearMap.mul_apply,s.HP_apply (by linarith [Nat.cast_nonneg (α := ℝ) j])]
    exact congrArg (fun y : D => (s.energy y : H))
      (Subtype.ext (DFunLike.congr_fun (s.panel_high j ht).1 x))
  have h₁ : s.panel j * s.HP d = s.HP d * s.panel j := by
    ext x
    rw [col h,ContinuousLinearMap.mul_apply,s.HP_apply hd,s.panel_reduce]
    exact congrArg (fun y : D => (s.energy y : H))
      (Subtype.ext (DFunLike.congr_fun (s.panel_high j h).2 x))
  have h₂ : s.HP ((j:ℝ)+1) * s.panel j = s.HP d * s.panel j := by
    ext x
    rw [col le_rfl,col h]
  rw [flow,h₂,add_mul,smul_mul_assoc,one_mul,sub_mul,smul_mul_assoc,
    mul_assoc,s.panel_idem,add_sub_cancel,mul_add,mul_smul_comm,mul_one,
    mul_sub,mul_smul_comm,s.panel_idem,← h₁,← mul_assoc,s.panel_idem,add_sub_cancel]
  exact ⟨rfl,rfl⟩

/-- A fixed output cut extends by the adjoint column. -/
theorem left_apply {d : ℝ} (hd : 0 ≤ d) (A : Ops D) (v : D) :
    adj (s.rightStar hd A) v = s.P d (A.act v) := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,← s.cut.hermitian d hd]
  have h : CoreAdjoint A.dagger.act A.act := by simpa only [A.involution] using A.dagger.pair
  exact h (s.cut.core hd u) v

end Sector


/-! ## Reconstruction from rapid interval columns -/

namespace Sector
variable (s : Sector D)

theorem disjoint {j k : ℕ} (h : j ≠ k) : s.panel j * s.panel k = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · have l : (j:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
    have e := (s.panel_high j l).2
    have z := (s.panel_low (Nat.ne_of_gt (Nat.zero_le j |>.trans_lt h))).1
    exact (congrArg (· * s.panel k) e.symm).trans (by rw [mul_assoc,z,mul_zero])
  · have l : (k:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    have e := (s.panel_high k l).1
    have z := (s.panel_low (Nat.ne_of_gt (Nat.zero_le k |>.trans_lt h))).2
    exact (congrArg (s.panel j * ·) e.symm).trans (by rw [← mul_assoc,z,zero_mul])

/-- Fast decay of a sequence of output vectors. -/
def Rapid (v : ℕ → D) : Prop :=
  ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, (1+(j:ℝ))^p * ‖v j‖ ≤ C

private theorem summable {v : ℕ → D} (h : Rapid v) :
    Summable fun j => (v j : H) := by
  obtain ⟨C,hc,g⟩ := h 2
  apply Summable.of_norm
  apply summable_of_sum_range_le (c := 2*C) (fun _ => norm_nonneg _)
  intro n
  refine (Finset.sum_le_sum ?_).trans (band_series hc n)
  intro j _
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  exact g j

/-- Closedness of the ambient Hamiltonian is needed because D with the
Hilbert norm can be incomplete. -/
private theorem graph_limit {v w : ℕ → D} {x y : H}
    (hv : Tendsto (fun n => (v n : H)) atTop (𝓝 x))
    (hw : Tendsto (fun n => (w n : H)) atTop (𝓝 y))
    (h : ∀ n, w n = v n + s.energy (v n)) : (x,y-x) ∈ s.G.graph := by
  have adjPair := LinearPMap.adjoint_isFormalAdjoint s.self.dense_domain
  rw [show s.G.adjoint = s.G from s.self] at adjPair
  have law (u : s.G.domain) : ⟪y-x,(u : H)⟫_ℂ = ⟪x,s.G u⟫_ℂ := by
    have l := (hw.sub hv).inner (𝕜 := ℂ) (tendsto_const_nhds (x := (u : H)))
    have r := hv.inner (𝕜 := ℂ) (tendsto_const_nhds (x := s.G u))
    apply tendsto_nhds_unique (l.congr' (Eventually.of_forall fun n => ?_)) r
    obtain ⟨a,ha,he⟩ := s.G.mem_graph_iff.mp (s.action (v n))
    dsimp only at ha he
    rw [h,Submodule.coe_add,add_sub_cancel_left,← ha,← he]
    exact adjPair a u
  have hx := s.G.mem_adjoint_domain_of_exists x ⟨y-x,law⟩
  have eq := LinearPMap.adjoint_apply_eq s.self.dense_domain (⟨x,hx⟩ : s.G.adjoint.domain) law
  have k : (x,y-x) ∈ s.G.adjoint.graph := s.G.adjoint.mem_graph_iff.mpr ⟨⟨x,hx⟩,rfl,eq⟩
  rwa [show s.G.adjoint = s.G from s.self] at k

private theorem sum_power (n : ℕ) {v : ℕ → D} (hv : Rapid v)
    (hs : ∀ j, v j ∈ s.shell j) :
    powerDomain s.G n (∑' j, (v j : H)) := by
  induction n generalizing v with
  | zero => trivial
  | succ n ih =>
    let w (j : ℕ) := v j + s.energy (v j)
    have hs' (j : ℕ) : w j ∈ s.shell j :=
      (s.shell j).add_mem (hs j) (s.shell_energy j _ (hs j))
    have hw : Rapid w := by
      intro p
      obtain ⟨C,hc,h⟩ := hv (p+1)
      refine ⟨2*C,by positivity,fun j => ?_⟩
      have e : ‖w j‖ ≤ 2 * (1+(j:ℝ)) * ‖v j‖ := by
        refine (norm_add_le _ _).trans ?_
        nlinarith only [(s.shell_bounds j _ (hs j)).2,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (norm_nonneg (v j))]
      refine (mul_le_mul_of_nonneg_left e (pow_nonneg (by positivity) p)).trans ?_
      specialize h j
      rw [pow_succ] at h
      linarith only [h]
    have cl := s.graph_limit (v := fun n => ∑ k ∈ Finset.range n, v k)
      (w := fun n => ∑ k ∈ Finset.range n, w k)
      (x := ∑' j, (v j : H)) (y := ∑' j, (w j : H))
      (by simpa only [Submodule.coe_sum] using (summable hv).hasSum.tendsto_sum_nat)
      (by simpa only [Submodule.coe_sum] using (summable hw).hasSum.tendsto_sum_nat)
      (fun n => by simp only [w,Finset.sum_add_distrib,map_sum])
    obtain ⟨a,ha,he⟩ := s.G.mem_graph_iff.mp cl
    dsimp only at ha he
    have hm : (∑' j, (v j : H)) ∈ s.G.domain := ha ▸ a.property
    refine ⟨hm,?_⟩
    rw [show (⟨_,hm⟩ : s.G.domain) = a from Subtype.ext ha.symm,he,add_sub_cancel]
    exact ih hw hs'

/-- Every rapid family of vectors in the correct unit bands has a
smooth sum. This gives the missing output vector for a matrix of
blocks, with no completeness postulate on the space of columns. -/
theorem assemble (v : ℕ → D) (hv : Rapid v) (hs : ∀ j, v j ∈ s.shell j) :
    ∃ z : D, ∀ j, s.pieces.piece j z = (v j : H) := by
  let y := ∑' j, (v j : H)
  have h : y ∈ D := (s.smooth y).mpr fun n => s.sum_power n hv hs
  refine ⟨⟨y,h⟩,fun j => ?_⟩
  have e := ((s.panel j).continuous.tendsto y).comp (summable hv).hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique e (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop j] with n hn
  change (v j : H) = s.panel j (∑ k ∈ Finset.range n, (v k : H))
  rw [map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hn)]
  · exact (s.in_shell.mp (hs j)).symm
  intro k _ hkj
  rw [← s.in_shell.mp (hs k),← ContinuousLinearMap.mul_apply,s.disjoint hkj.symm]
  rfl

end Sector


/-! ## Smooth smearing on spacetime and on time lines

A parameter space is allowed to be the full spacetime or a line at
a fixed spatial position. The distinguished direction advances time
at unit speed. The same proof constructs both operators on D.
-/

open scoped SchwartzMap

structure Chart (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  eval : Y → X
  cont : Continuous eval
  axis : Y
  advance : ∀ t : Y, ∀ h : ℝ, eval (t + h • axis) = eval t + h • basis 0

namespace Chart

def line (x : X) : Chart ℝ where
  eval t := x + t • basis 0
  cont := continuous_const.add (continuous_id.smul continuous_const)
  axis := 1
  advance t h := by rw [smul_eq_mul,mul_one,add_smul,add_assoc]

def time : Chart ℝ where
  eval t := t • basis 0
  cont := continuous_id.smul continuous_const
  axis := 1
  advance t h := by rw [smul_eq_mul,mul_one,add_smul]

def spacetime : Chart X where
  eval := id
  cont := continuous_id
  axis := basis 0
  advance _ _ := rfl

def cap (j k : ℕ) := 1+(j:ℝ)+k

theorem cap_pos (j k : ℕ) : 0 < cap j k := by unfold cap; positivity

def cost (A : Point s) := A.cost * 2^A.order

theorem cost_nonneg (A : Point s) : 0 ≤ cost A := mul_nonneg A.nonneg (by positivity)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (a : Chart Y) (m : Motion s) (A : Point s)

def matrix (j k : ℕ) (t : Y) : Op :=
  s.panel j * (m.tr (cap j k)).orbit (A.block (cap j k)) (a.eval t) * s.panel k

theorem continuous (j k : ℕ) : Continuous (matrix a m A j k) := by
  have d := ((m.tr (cap j k)).differentiable (A.block (cap j k))).continuous
  exact (continuous_const.mul (d.comp a.cont)).mul continuous_const

theorem point (j k : ℕ) (t : Y) :
    ‖matrix a m A j k t‖ ≤ cost A * (1+(j:ℝ)+k)^A.order := by
  refine (block_norm _ _ _ (s.panel_contract j) (s.panel_contract k)).trans
    (((m.tr _).bound _ _).trans ((A.bound (cap_pos j k)).trans ?_))
  rw [cost,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold cap; positivity)
    (by unfold cap; linarith [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) k]) _) A.nonneg

theorem derivative (g : Generators m) (j k : ℕ) (t : Y) :
    HasLineDerivAt ℝ (matrix a m A j k)
      (timeAction 1 (s.flow j) (s.flow k) (matrix a m A j k t)) t a.axis := by
  let d := cap j k
  have hj : (j:ℝ)+1 ≤ d := by unfold d cap; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk : (k:ℝ)+1 ≤ d := by unfold d cap; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hd : 0 < d := cap_pos j k
  have e : g.omega 0 d = s.HP d := by
    rw [Generators.omega,dif_pos hd,g.time,Sector.HP,dif_pos hd.le]
  have h := g.direction 0 A.block hd (a.eval t)
  rw [g.orbit_diff 0 A.block hd,e] at h
  let W := (m.tr d).orbit (A.block d) (a.eval t)
  have law : s.panel j * timeAction 1 (s.HP d) (s.HP d) W * s.panel k =
      timeAction 1 (s.flow j) (s.flow k) (s.panel j * W * s.panel k) := by
    let z : ℂ := Complex.I * (↑(1:ℝ) : ℂ)
    change s.panel j * (z • (s.HP d * W - W * s.HP d)) * s.panel k =
      z • (s.flow j * (s.panel j * W * s.panel k) - (s.panel j * W * s.panel k) * s.flow k)
    rw [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (s.flow j), (s.panel_generator j hj).1,
      (s.panel_generator k hk).2,mul_assoc]
  unfold HasLineDerivAt at h ⊢
  have h' := (h.const_mul (s.panel j)).mul_const (s.panel k)
  rw [law] at h'
  simpa only [matrix,a.advance,d] using h'


variable [MeasureSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  [Measure.IsAddHaarMeasure (volume : Measure Y)]

def average (f : 𝓢(Y, ℂ)) (j k : ℕ) : Op :=
  ∫ t, f t • matrix a m A j k t

theorem integrable (f : 𝓢(Y, ℂ)) (j k : ℕ) :
    Integrable (fun t => f t • matrix a m A j k t) :=
  smear_integrable volume f (continuous a m A j k) (point a m A j k)

theorem projected (f : 𝓢(Y, ℂ)) (j k : ℕ) (x : H) :
    s.panel j (average a m A f j k x) = average a m A f j k x := by
  rw [average,ContinuousLinearMap.integral_apply (integrable a m A f j k),
    ← (s.panel j).integral_comp_comm ((integrable a m A f j k).apply_continuousLinearMap x)]
  apply integral_congr_ae
  filter_upwards with t
  rw [ContinuousLinearMap.smul_apply,map_smul,← ContinuousLinearMap.mul_apply,
    matrix,← mul_assoc,← mul_assoc,s.panel_idem]

variable {m A}
variable (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
include g pos

private theorem summation (A : Point s) (f : 𝓢(Y, ℂ)) (u : D) (r : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ j n : ℕ, (1+(j:ℝ))^r *
      ∑ k ∈ Finset.range n, ‖average a m A f j k (s.pieces.piece k u)‖ ≤ L := by
  let C := 3^(r+A.order+2) * weightIntegral (volume : Measure Y) * cost A
  let B := blockTest volume a.axis (r+A.order+2) f
  let K := 2^(r+A.order)*C*B * s.pieces.p (r+A.order+2) u
  have hc : 0 ≤ C := by
    have hw := weightIntegral_nonneg (volume : Measure Y)
    have hh := cost_nonneg A
    unfold C
    positivity
  have hb : 0 ≤ B := apply_nonneg _ _
  have hk : 0 ≤ K := mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨2*K,by positivity,fun j n => ?_⟩
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans (band_series hk n)
  intro k _
  exact unit_energy_term (E := s.pieces) (r := r) (m := A.order) (j := j) (k := k)
    hc hb (unit_smear volume f _ _ (s.unit_interval pos j) (s.unit_interval pos k)
      (continuous a m A j k) (point a m A j k) (derivative a m A g j k)) u

def column (m : Motion s) (A : Point s) (f : 𝓢(Y, ℂ)) (u : D) (j : ℕ) : H :=
  ∑' k, average a m A f j k (s.pieces.piece k u)

private theorem column_limit (A : Point s) (f : 𝓢(Y, ℂ)) (u : D) (j : ℕ) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, average a m A f j k (s.pieces.piece k u))
      atTop (𝓝 (column a m A f u j)) := by
  obtain ⟨L,_,h⟩ := summation a g pos A f u 0
  have v := summable_of_sum_range_le (c := L)
    (f := fun k => ‖average a m A f j k (s.pieces.piece k u)‖)
    (fun _ => norm_nonneg _) (by simpa only [pow_zero,one_mul] using h j)
  exact v.of_norm.hasSum.tendsto_sum_nat

private theorem column_fixed (A : Point s) (f : 𝓢(Y, ℂ)) (u : D) (j : ℕ) :
    s.panel j (column a m A f u j) = column a m A f u j := by
  have h := column_limit a g pos A f u j
  refine tendsto_nhds_unique ((s.panel j).continuous.tendsto _ |>.comp h)
    (h.congr (fun n => ?_))
  simp only [Function.comp_apply,map_sum,projected]

def Resolves (m : Motion s) (A : Point s) (f : 𝓢(Y, ℂ)) (u z : D) :=
  ∀ j, Tendsto (fun n => ∑ k ∈ Finset.range n, average a m A f j k (s.pieces.piece k u))
    atTop (𝓝 (s.pieces.piece j z))

theorem existence (A : Point s) (f : 𝓢(Y, ℂ)) (u : D) : ∃ z : D, Resolves a m A f u z := by
  let v : ℕ → D := fun j => ⟨column a m A f u j,by
    rw [← column_fixed a g pos A f u j]
    exact s.panel_core j _⟩
  have hv : Sector.Rapid v := by
    intro r
    obtain ⟨L,hL,h⟩ := summation a g pos A f u r
    refine ⟨L,hL,fun j => ?_⟩
    apply le_of_tendsto ((column_limit a g pos A f u j).norm.const_mul ((1+(j:ℝ))^r))
    refine Eventually.of_forall fun n => ?_
    exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans (h j n)
  obtain ⟨z,hz⟩ := s.assemble v hv (fun j => s.in_shell.mpr (column_fixed a g pos A f u j))
  refine ⟨z,fun j => ?_⟩
  rw [hz]
  exact column_limit a g pos A f u j


def value (A : Point s) (f : 𝓢(Y, ℂ)) (u : D) : D :=
  (existence a g pos A f u).choose

theorem resolves (A : Point s) (f : 𝓢(Y, ℂ)) (u : D) :
    Resolves a m A f u (value a g pos A f u) :=
  (existence a g pos A f u).choose_spec

theorem identifies {f : 𝓢(Y, ℂ)} {u z : D} (h : Resolves a m A f u z) :
    value a g pos A f u = z := by
  apply sub_eq_zero.mp
  apply s.pieces.sep
  intro j
  rw [map_sub,sub_eq_zero]
  exact tendsto_nhds_unique (resolves a g pos A f u j) (h j)

omit g pos in
private theorem average_add (m : Motion s) (A : Point s) (f h : 𝓢(Y, ℂ)) (j k : ℕ) :
    average a m A (f+h) j k = average a m A f j k + average a m A h j k := by
  unfold average
  rw [← integral_add (integrable a m A f j k) (integrable a m A h j k)]
  apply integral_congr_ae
  filter_upwards with t
  exact add_smul (f t) (h t) (matrix a m A j k t)

omit g pos [BorelSpace Y] [FiniteDimensional ℝ Y] [Measure.IsAddHaarMeasure (volume : Measure Y)] in
private theorem average_smul (m : Motion s) (A : Point s) (c : ℂ) (f : 𝓢(Y, ℂ)) (j k : ℕ) :
    average a m A (c • f) j k = c • average a m A f j k := by
  unfold average
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with t
  exact smul_assoc c (f t) (matrix a m A j k t)

def smear (A : Point s) : 𝓢(Y, ℂ) →ₗ[ℂ] Module.End ℂ D where
  toFun f :=
    { toFun := value a g pos A f
      map_add' := by
        intro u v
        apply identifies a g pos
        intro j
        rw [map_add]
        refine ((resolves a g pos A f u j).add (resolves a g pos A f v j)).congr (fun n => ?_)
        simp only [map_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        change value a g pos A f (c • u) = c • value a g pos A f u
        apply identifies a g pos
        intro j
        rw [map_smul]
        refine ((resolves a g pos A f u j).const_smul c).congr (fun n => ?_)
        simp only [map_smul,Finset.smul_sum] }
  map_add' := by
    intro f h
    apply LinearMap.ext
    intro u
    change value a g pos A (f+h) u = value a g pos A f u + value a g pos A h u
    apply identifies a g pos
    intro j
    rw [map_add]
    refine ((resolves a g pos A f u j).add (resolves a g pos A h u j)).congr (fun n => ?_)
    simp only [average_add,ContinuousLinearMap.add_apply,Finset.sum_add_distrib]
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro u
    change value a g pos A (c • f) u = c • value a g pos A f u
    apply identifies a g pos
    intro j
    rw [map_smul]
    refine ((resolves a g pos A f u j).const_smul c).congr (fun n => ?_)
    simp only [average_smul,ContinuousLinearMap.smul_apply,Finset.smul_sum]


theorem energy (A : Point s) (r : ℕ) (f : 𝓢(Y, ℂ)) (u : D) :
    s.pieces.p r (smear a g pos A f u) ≤
      2 * (2^(r+A.order) * (3^(r+A.order+2) * weightIntegral (volume : Measure Y) * cost A) *
        blockTest volume a.axis (r+A.order+2) f * s.pieces.p (r+A.order+2) u) := by
  have hw := weightIntegral_nonneg (volume : Measure Y)
  have hh := cost_nonneg A
  exact unit_energy_sum (E := s.pieces) (r := r) (m := A.order)
    (C := 3^(r+A.order+2) * weightIntegral (volume : Measure Y) * cost A)
    (B := blockTest volume a.axis (r+A.order+2) f) (by positivity) (apply_nonneg _ _)
    (average a m A f) u _ (fun j k =>
      unit_smear volume f _ _ (s.unit_interval pos j) (s.unit_interval pos k)
        (continuous a m A j k) (point a m A j k) (derivative a m A g j k))
    (resolves a g pos A f u)

/-- The value on the j,k corner is fixed before summing any infinite
series. In particular the choice of a representative above is unique. -/
theorem on_shell (A : Point s) (f : 𝓢(Y, ℂ)) (j k : ℕ) {v : D} (hv : v ∈ s.shell k) :
    s.panel j (smear a g pos A f v) = average a m A f j k v := by
  have h := resolves a g pos A f v j
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hn)]
  · exact congrArg (average a m A f j k) (s.in_shell.mp hv).symm
  intro l _ hlk
  have he : s.pieces.piece l v = 0 := by
    change s.panel l v = 0
    rw [← s.in_shell.mp hv,← ContinuousLinearMap.mul_apply,s.disjoint hlk]
    rfl
  rw [he,map_zero]

omit g pos [BorelSpace Y] [FiniteDimensional ℝ Y] [Measure.IsAddHaarMeasure (volume : Measure Y)] [MeasureSpace Y] in
theorem orbit (m : Motion s) (A : Point s) {d : ℝ} (hd : 0 < d)
    (x y : H) (t : Y) :
    ⟪x,(m.tr d).orbit (A.block d) (a.eval t) y⟫_ℂ =
      A.form (m.move (a.eval t) (s.cut.core hd.le x))
        (m.move (a.eval t) (s.cut.core hd.le y)) := by
  rw [Translations.orbit,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left,A.matrix hd]
  have e₁ : s.cut.core hd.le (adj ((m.tr d).L (a.eval t)) x) =
      m.move (a.eval t) (s.cut.core hd.le x) := Subtype.ext (m.left d hd _ x)
  have e₂ : s.cut.core hd.le ((m.tr d).R (a.eval t) y) =
      m.move (a.eval t) (s.cut.core hd.le y) := Subtype.ext (m.right d hd _ y)
  rw [e₁,e₂]

omit g pos [BorelSpace Y] [FiniteDimensional ℝ Y] [Measure.IsAddHaarMeasure (volume : Measure Y)] [MeasureSpace Y] in
theorem shell_orbit (m : Motion s) (A : Point s) {j k : ℕ} {u v : D}
    (hu : u ∈ s.shell j) (hv : v ∈ s.shell k) (t : Y) :
    ⟪(u : H),matrix a m A j k t v⟫_ℂ =
      A.form (m.move (a.eval t) u) (m.move (a.eval t) v) := by
  have high {l : ℕ} {w : D} (hw : w ∈ s.shell l) (h : (l:ℝ)+1 ≤ cap j k) :
      s.cut.core (cap_pos j k).le w = w := by
    apply Subtype.ext
    change s.P (cap j k) w = (w : H)
    rw [← s.in_shell.mp hw,← ContinuousLinearMap.mul_apply,(s.panel_high l h).1]
  rw [matrix,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    s.in_shell.mp hv,← ContinuousLinearMap.adjoint_inner_left,s.panel_self,
    s.in_shell.mp hu,orbit a m A (cap_pos j k)]
  rw [high hu (by unfold cap; linarith [Nat.cast_nonneg (α := ℝ) k]),
    high hv (by unfold cap; linarith [Nat.cast_nonneg (α := ℝ) j])]

theorem shell_form (A : Point s) (f : 𝓢(Y, ℂ)) {j k : ℕ} {u v : D}
    (hu : u ∈ s.shell j) (hv : v ∈ s.shell k) :
    ⟪u,smear a g pos A f v⟫_ℂ =
      ∫ t, f t * A.form (m.move (a.eval t) u) (m.move (a.eval t) v) := by
  have h : ⟪(u : H),s.panel j (smear a g pos A f v)⟫_ℂ = ⟪u,smear a g pos A f v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,s.panel_self,s.in_shell.mp hu]
    rfl
  rw [← h,on_shell a g pos A f j k hv,average,
    ContinuousLinearMap.integral_apply (integrable a m A f j k),
    ← integral_inner ((integrable a m A f j k).apply_continuousLinearMap v)]
  apply integral_congr_ae
  filter_upwards with t
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,shell_orbit a m A hu hv]


end Chart

namespace Sector
variable (s : Sector D)

def part (j : ℕ) (u : D) : D := ⟨s.panel j u,s.panel_core j u⟩

theorem part_mem (j : ℕ) (u : D) : s.part j u ∈ s.shell j :=
  s.in_shell.mpr (DFunLike.congr_fun (s.panel_idem j) (u : H))

def trunc (n : ℕ) (u : D) : D := ∑ j ∈ Finset.range n, s.part j u

theorem trunc_limit (u : D) : Tendsto (fun n => s.trunc n u) atTop (𝓝 u) := by
  apply tendsto_subtype_rng.mpr
  simpa only [trunc,Submodule.coe_sum,part] using s.panels_limit u

theorem summation_bound (u : D) : ‖u‖ ≤ 2 * s.pieces.p 2 u := by
  refine le_of_tendsto (s.panels_limit u).norm (Eventually.of_forall fun n => ?_)
  rw [s.panels_sum]
  exact (congrArg norm (s.pieces_read u n)).symm.le.trans (s.pieces.read_bound n u)

theorem trunc_bound (r n : ℕ) (u : D) :
    s.pieces.p r (u - s.trunc n u) ≤ s.pieces.p (r+1) u / (1+(n:ℝ)) := by
  apply s.pieces.least
  intro j
  have eq (k : ℕ) (h : k ≠ j) : s.pieces.piece j (s.part k u) = 0 :=
    DFunLike.congr_fun (s.disjoint h.symm) (u : H)
  rw [map_sub,trunc,map_sum]
  by_cases hj : j < n
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj) (fun k _ => eq k),
      show s.pieces.piece j (s.part j u) = s.pieces.piece j u from
        s.in_shell.mp (s.part_mem j u),sub_self,norm_zero,mul_zero]
    exact div_nonneg (apply_nonneg _ _) (by positivity)
  rw [Finset.sum_eq_zero (fun k hk => eq k ((Finset.mem_range.mp hk).trans_le
    (le_of_not_gt hj)).ne),sub_zero,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (s.pieces.dom (r+1) j u)
  rw [pow_succ,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (Nat.cast_le.mpr (le_of_not_gt hj)) _) (by positivity)) (norm_nonneg _)

theorem trunc_energy (r : ℕ) (u : D) :
    Tendsto (fun n => s.pieces.p r (u - s.trunc n u)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 + (n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
  exact squeeze_zero (fun _ => apply_nonneg _ _) (fun n => s.trunc_bound r n u)
    (tendsto_const_nhds.div_atTop h)

theorem time_limit {k : ℕ} {C : ℝ} (T : TimeField s.pieces k C) (f : TimeTest) (v : D) :
    Tendsto (fun n => T.smear f (s.trunc n v)) atTop (𝓝 (T.smear f v)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let c := unitCost 2 k C * blockTest volume (1 : ℝ) (2+k+2) f
  have lim := (s.trunc_energy (2+k+2) v).const_mul (2*c)
  rw [mul_zero] at lim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim
  rw [norm_sub_rev,← map_sub,mul_assoc]
  exact (s.summation_bound _).trans (mul_le_mul_of_nonneg_left (T.energy _ _ _) (by positivity))

end Sector

namespace Chart
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]


def conjugateTest (f : 𝓢(Y, ℂ)) : 𝓢(Y, ℂ) :=
  let B : ℂ →L[ℝ] ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip.comp Complex.conjCLE.toContinuousLinearMap
  SchwartzMap.bilinLeftCLM B (Function.HasTemperateGrowth.const (1:ℝ)) f

theorem conjugate_value (f : 𝓢(Y, ℂ)) (t : Y) :
    conjugateTest f t = conj (f t) := by
  change (1:ℝ) • conj (f t) = _
  exact one_smul _ _

variable [MeasureSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  [Measure.IsAddHaarMeasure (volume : Measure Y)]
variable (a : Chart Y) (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)


theorem limit (A : Point s) (f : 𝓢(Y, ℂ)) (v : D) :
    Tendsto (fun n => smear a g pos A f (s.trunc n v)) atTop (𝓝 (smear a g pos A f v)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let c := 2^(2+A.order) * (3^(2+A.order+2) * weightIntegral (volume : Measure Y) * cost A) *
    blockTest volume a.axis (2+A.order+2) f
  have lim := (s.trunc_energy (2+A.order+2) v).const_mul c
  rw [mul_zero] at lim
  have w := (lim.const_mul 2).const_mul 2
  rw [mul_zero,mul_zero] at w
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) w
  rw [norm_sub_rev,← map_sub]
  exact (s.summation_bound _).trans
    (mul_le_mul_of_nonneg_left (energy a g pos A 2 f (v - s.trunc n v)) (by positivity))

/-- The adjoint pair is determined by the original point pairing on
finite intervals. Sending both energy cutoffs to infinity is justified
by the derived energy estimate for the reconstructed fields. -/
theorem pair {A B : Point s} (dual : ∀ u v : D, B.form u v = conj (A.form v u))
    (f : 𝓢(Y, ℂ)) : CoreAdjoint (smear a g pos A f) (smear a g pos B (conjugateTest f)) := by
  have h {j k : ℕ} {u v : D} (hu : u ∈ s.shell j) (hv : v ∈ s.shell k) :
      ⟪smear a g pos A f u,v⟫_ℂ = ⟪u,smear a g pos B (conjugateTest f) v⟫_ℂ := by
    rw [← inner_conj_symm,shell_form a g pos A f hv hu,
      shell_form a g pos B (conjugateTest f) hu hv,← integral_conj]
    apply integral_congr_ae
    filter_upwards with t
    rw [map_mul,conjugate_value,dual]
  intro u v
  have p := (limit a g pos A f u).inner (𝕜 := ℂ) (s.trunc_limit v)
  have q := (s.trunc_limit u).inner (𝕜 := ℂ)
    (limit a g pos B (conjugateTest f) v)
  refine tendsto_nhds_unique (p.congr' (Eventually.of_forall fun n => ?_)) q
  change ⟪smear a g pos A f (s.trunc n u),s.trunc n v⟫_ℂ =
    ⟪s.trunc n u,smear a g pos B (conjugateTest f) (s.trunc n v)⟫_ℂ
  simp only [Sector.trunc,map_sum,sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    h (s.part_mem k u) (s.part_mem j v)


theorem cut_form (A : Point s) (f : 𝓢(Y, ℂ)) (d : ℝ) (hd : 0 < d) (u v : H) :
    ⟪s.cut.core hd.le u,smear a g pos A f (s.cut.core hd.le v)⟫_ℂ =
      ⟪u,(∫ t : Y, f t • (m.tr d).orbit (A.block d) (a.eval t)) v⟫_ℂ := by
  let M : Op := ∫ t : Y, f t • (m.tr d).orbit (A.block d) (a.eval t)
  have hi : Integrable (fun t : Y => f t • (m.tr d).orbit (A.block d) (a.eval t)) :=
    smear_integrable volume f (((m.tr d).differentiable _).continuous.comp
      a.cont) fun _ => (m.tr d).bound _ _
  have e (x y : H) : ⟪x,M y⟫_ℂ =
      ∫ t, f t * A.form (m.move (a.eval t) (s.cut.core hd.le x))
        (m.move (a.eval t) (s.cut.core hd.le y)) := by
    unfold M
    rw [ContinuousLinearMap.integral_apply hi,
      ← integral_inner (hi.apply_continuousLinearMap y)]
    apply integral_congr_ae
    filter_upwards with t
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,orbit a m A hd]
  have cut (x : D) (hx : s.P d x = (x : H)) (j : ℕ) :
      s.cut.core hd.le (s.part j x) = s.part j x := by
    have comm (b : ℝ) (hb : 0 ≤ b) : s.P d (s.P b x) = s.P b x := by
      rcases le_total b d with h | h
      · exact s.nest hb h _
      exact (s.reverse_nest hd.le h _).trans ((congrArg (s.P b) hx.symm).trans
        (s.nest hd.le h _)).symm
    apply Subtype.ext
    change s.P d (s.panel j x) = s.panel j x
    rw [Sector.panel,ContinuousLinearMap.sub_apply,map_sub,comm _ (by positivity),Sector.lower]
    split
    · simp
    · rw [comm _ (Nat.cast_nonneg _)]
  have main (x y : D) (hx : s.P d x = (x : H)) (hy : s.P d y = (y : H)) :
      ⟪x,smear a g pos A f y⟫_ℂ = ⟪(x : H),M y⟫_ℂ := by
    obtain ⟨n,hn⟩ := exists_nat_gt d
    have hn' : 0 < n := by exact_mod_cast hd.trans hn
    have sum (z : D) (hz : s.P d z = (z : H)) : s.trunc n z = z := by
      apply Subtype.ext
      change ((s.trunc n z : D) : H) = _
      simp only [Sector.trunc,Submodule.coe_sum,Sector.part,s.panels_sum,Sector.lower,if_neg hn'.ne']
      exact (congrArg (s.P n) hz.symm).trans ((s.nest hd.le hn.le _).trans hz)
    rw [← sum x hx,← sum y hy]
    simp only [Sector.trunc,map_sum,Submodule.coe_sum,sum_inner,inner_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [shell_form a g pos A f (s.part_mem k x) (s.part_mem j y),e,cut x hx,cut y hy]
  rw [main _ _ (s.cut.core_fixed hd.le u) (s.cut.core_fixed hd.le v)]
  change ⟪(s.cut.core hd.le u : H),M (s.cut.core hd.le v)⟫_ℂ = ⟪u,M v⟫_ℂ
  have fixed (x : H) : s.cut.core hd.le (s.cut.core hd.le x) = s.cut.core hd.le x :=
    Subtype.ext (s.cut.core_fixed hd.le x)
  rw [e,e,fixed,fixed]


end Chart


namespace Temporal

abbrev cap := Chart.cap
abbrev cost (A : Point s) := Chart.cost A
abbrev matrix (m : Motion s) (A : Point s) := Chart.matrix Chart.time m A
abbrev conjugateTest (f : TimeTest) := Chart.conjugateTest f

theorem cap_pos (j k : ℕ) : 0 < cap j k := Chart.cap_pos j k

variable (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)

abbrev smear (A : Point s) := Chart.smear Chart.time g pos A

/-- The official C.1 matrix interface on the time axis. -/
def field (A : Point s) : TimeField s.pieces A.order (cost A) where
  nonneg := Chart.cost_nonneg A
  smear := smear g pos A
  flow := s.flow
  unit := s.unit_interval pos
  block := matrix m A
  cont := Chart.continuous Chart.time m A
  point := Chart.point Chart.time m A
  derivative := Chart.derivative Chart.time m A g
  resolve := Chart.resolves Chart.time g pos A

theorem pair {A B : Point s} (dual : ∀ u v : D, B.form u v = conj (A.form v u))
    (f : TimeTest) : CoreAdjoint (smear g pos A f) (smear g pos B (conjugateTest f)) :=
  Chart.pair Chart.time g pos dual f

theorem cut_form (A : Point s) (f : TimeTest) (d : ℝ) (hd : 0 < d) (u v : H) :
    ⟪s.cut.core hd.le u,smear g pos A f (s.cut.core hd.le v)⟫_ℂ =
      ⟪u,(∫ t : ℝ, f t • (m.tr d).orbit (A.block d) (t • basis 0)) v⟫_ℂ :=
  Chart.cut_form Chart.time g pos A f d hd u v

end Temporal


namespace Tests

variable (t : Tests S)

/-- The genuine complex Schwartz test of a real compact smear. -/
def complexify (f : t.compact) : 𝓢(X, ℂ) where
  toFun x := (t.val f x : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp (t.smooth f)
  decay' k n := by
    let u := fun x => (t.val f x : ℂ)
    have hs : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp (t.smooth f)
    have hc : HasCompactSupport u :=
      (show HasCompactSupport (t.val f) from f.property).comp_left
        (g := Complex.ofReal) (by simp)
    have h : HasCompactSupport (fun x => ‖x‖^k * ‖iteratedFDeriv ℝ n u x‖) :=
      (hc.iteratedFDeriv (𝕜 := ℝ) n).norm.mul_left
    have hi : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)
    obtain ⟨C,hC⟩ := h.exists_bound_of_continuous
      ((continuous_norm.pow k).mul (hs.continuous_iteratedFDeriv hi).norm)
    exact ⟨C,fun x => le_trans (le_abs_self _) (hC x)⟩

def schwartz : t.compact →ₗ[ℝ] 𝓢(X, ℂ) where
  toFun := t.complexify
  map_add' f h := by
    ext x
    change (↑(t.val (f.val + h.val) x) : ℂ) = ↑(t.val f x) + ↑(t.val h x)
    rw [map_add,Pi.add_apply,Complex.ofReal_add]
  map_smul' r f := by
    ext x
    change (↑(t.val (r • f.val) x) : ℂ) = r • (t.val f x : ℂ)
    rw [map_smul,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.real_smul]

end Tests

namespace Chart
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  [Measure.IsAddHaarMeasure (volume : Measure Y)]
  (a : Chart Y) (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
  {A B : Point s} (dual : ∀ u v : D, B.form u v = conj (A.form v u))

def operator (f : 𝓢(Y, ℂ)) : Ops D :=
  ⟨a.smear g pos A f,a.smear g pos B (conjugateTest f),a.pair g pos dual f⟩

theorem compressed (f : 𝓢(Y, ℂ)) {d : ℝ} (hd : 0 < d) :
    s.compress hd.le (a.operator g pos dual f) =
      ∫ x, f x • (m.tr d).orbit (A.block d) (a.eval x) := by
  ext y
  apply ext_inner_left ℂ
  intro x
  change ⟪x,s.P d ((a.operator g pos dual f).act (s.cut.core hd.le y) : H)⟫_ℂ = _
  rw [← s.cut.hermitian d hd.le]
  exact a.cut_form g pos A f d hd x y

end Chart

namespace Fields

variable (F : Fields m t Λ) (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)

/-- Schwartz extension on D, determined by the cut forms alone. -/
def schwartz (a : Λ) (f : 𝓢(X, ℂ)) : Ops D :=
  Chart.spacetime.operator g pos (F.conjugate a) f

theorem compact_eq (a : Λ) (f : t.compact) :
    F.generator a f = F.schwartz g pos a (t.schwartz f) := by
  apply s.ext
  intro d hd
  rw [← F.read_eq a f.property,F.test a d hd _ f.property,schwartz,
    Chart.compressed _ _ _ _ _ hd]
  apply integral_congr_ae
  filter_upwards with x
  exact (Complex.coe_smul (t.val f x) ((m.tr d).orbit ((F.point a).block d) x)).symm

include g pos in
theorem compact_energy (a : Λ) (f : t.compact) (r : ℕ) (u : D) :
    let A := F.point a
    s.pieces.p r ((F.generator a f).act u) ≤
      2 * (2^(r+A.order) * (3^(r+A.order+2) * weightIntegral (volume : Measure X) *
        Chart.cost A) * blockTest volume (basis 0) (r+A.order+2) (t.schwartz f) *
        s.pieces.p (r+A.order+2) u) := by
  rw [F.compact_eq g pos]
  exact Chart.spacetime.energy g pos (F.point a) r (t.schwartz f) u

end Fields

namespace Fields
variable (F : Fields m t Λ) (g : Generators m) (q : Charges g F.grade)

/-- Time smearing at fixed spatial position on the original domain.
The input is a complex Schwartz test. -/
def timeRead (a : Λ) (f : TimeTest) : Ops D :=
  ⟨Temporal.smear g q.positive (F.point a) f,
    Temporal.smear g q.positive (F.point (F.dual a)) (Temporal.conjugateTest f),
    Temporal.pair g q.positive (F.conjugate a) f⟩

theorem time_star (a : Λ) (f : TimeTest) :
    (F.timeRead g q a f).dagger = F.timeRead g q (F.dual a) (Temporal.conjugateTest f) := by
  apply Subtype.ext
  exact (F.timeRead g q a f).pair.unique (Temporal.pair g q.positive (F.conjugate a) f)

theorem time_test (a : Λ) (f : TimeTest) {d : ℝ} (hd : 0 < d) :
    s.compress hd.le (F.timeRead g q a f) =
      ∫ t : ℝ, f t • (m.tr d).orbit ((F.point a).block d) (t • basis 0) := by
  ext y
  apply ext_inner_left ℂ
  intro x
  change ⟪x,s.P d ((F.timeRead g q a f).act (s.cut.core hd.le y) : H)⟫_ℂ = _
  rw [← s.cut.hermitian d hd.le]
  exact Temporal.cut_form g q.positive (F.point a) f d hd x y

end Fields

/-! ## The graded algebra of finite words -/

namespace Fields
variable (F : Fields m t Λ)

def degree : List (Λ × t.compact) → Bool
  | [] => false
  | a :: w => xor (F.parity a.1) (degree w)

omit [CompleteSpace H] in
private theorem cross {A B C : EndD} {p q : Bool}
    (h : A * B = sign p • (B * A)) (k : A * C = sign q • (C * A)) :
    A * (B * C) = sign (xor p q) • (B * C * A) := by
  have e : sign (xor p q) = sign p * sign q := by cases p <;> cases q <;> simp [sign]
  rw [← mul_assoc,h,smul_mul_assoc,mul_assoc,k,mul_smul_comm,smul_smul,e,mul_assoc]

omit [CompleteSpace H] in
private theorem cross_left {A B C : EndD} {p q : Bool}
    (h : A * C = sign p • (C * A)) (k : B * C = sign q • (C * B)) :
    A * B * C = sign (xor p q) • (C * (A * B)) := by
  have e : sign (xor p q) = sign q * sign p := by cases p <;> cases q <;> simp [sign]
  rw [mul_assoc,k,mul_smul_comm,← mul_assoc,h,smul_mul_assoc,smul_smul,e,mul_assoc]

theorem graded_word (w : List (Λ × t.compact)) :
    F.grade.core * (F.word w).act = sign (F.degree w) • ((F.word w).act * F.grade.core) := by
  induction w with
  | nil =>
    change F.grade.core * 1 = sign false • (1 * F.grade.core)
    simp [sign]
  | cons a w ih =>
    rw [F.word_cons]
    exact cross (F.homogeneous a.1 a.2) ih

theorem graded_local (w v : List (Λ × t.compact))
    (h : ∀ a ∈ w, ∀ b ∈ v, Apart (tsupport (t.val a.2)) (tsupport (t.val b.2))) :
    (F.word w).act * (F.word v).act =
      sign (F.degree w && F.degree v) • ((F.word v).act * (F.word w).act) := by
  have single (a : Λ × t.compact) (ha : a ∈ w) :
      F.smear a.1 a.2 * (F.word v).act =
        sign (F.parity a.1 && F.degree v) • ((F.word v).act * F.smear a.1 a.2) := by
    induction v with
    | nil =>
      change F.smear a.1 a.2 * 1 = sign (_ && false) • (1 * F.smear a.1 a.2)
      simp [sign]
    | cons b v ih =>
      have e : ∀ p q r : Bool, (p && xor q r) = xor (p && q) (p && r) := by
        intro p q r; cases p <;> cases q <;> cases r <;> rfl
      rw [F.word_cons,degree,e]
      exact cross (F.local_comm _ _ _ _ (h a ha b (List.mem_cons_self)))
        (ih (fun x hx y hy => h x hx y (List.mem_cons_of_mem _ hy)))
  clear h
  induction w with
  | nil =>
    change 1 * (F.word v).act = sign (false && _) • ((F.word v).act * 1)
    simp [sign]
  | cons a w ih =>
    have e : ∀ p q r : Bool, (xor p q && r) = xor (p && r) (q && r) := by
      intro p q r; cases p <;> cases q <;> cases r <;> rfl
    rw [F.word_cons,degree,e]
    exact cross_left (single a (List.mem_cons_self))
      (ih (fun b hb => single b (List.mem_cons_of_mem _ hb)))

end Fields


namespace Packet

/-- A fixed smooth positive approximate identity, independent of all
operator, spin, energy, radius-of-measurement and charge parameters. -/
def standard : Packet :=
  let b : ContDiffBump (0 : X) := ⟨1,2,by norm_num,by norm_num⟩
  { p := {
      f := b.normed volume
      cont := b.continuous_normed
      supp := b.hasCompactSupport_normed
      pos := b.nonneg_normed
      mass := b.integral_normed
      radius := fun n => (1+(n:ℝ))⁻¹
      shrink := by
        have hn : Tendsto (fun n : ℕ => 1 + (n:ℝ)) atTop atTop :=
          tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
        exact hn.inv_tendsto_atTop }
    smooth := b.contDiff_normed
    pos := fun n => by change 0 < (1+(n:ℝ))⁻¹; positivity }

end Packet

namespace Fields
variable (F : Fields m t Λ)

/-- Point recovery is also valid for non-self-conjugate generators. -/
theorem point_recovery (a : Λ) (p : Packet) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n => s.compress hd.le (F.read a (p.probe t n))) atTop
      (𝓝 ((F.point a).block d)) := by
  have h := p.p.point ((m.tr d).differentiable ((F.point a).block d)).continuous
    ((m.tr d).bound ((F.point a).block d))
  rw [(m.tr d).origin] at h
  exact h.congr fun n => (p.integrate t _ n).trans (F.test a d hd _ (p.valid t n)).symm

theorem grade_block (a : Λ) {d : ℝ} (hd : 0 < d) :
    F.grade.Γ * (F.point a).block d = sign (F.parity a) • ((F.point a).block d * F.grade.Γ) := by
  have h := F.point_recovery a Packet.standard hd
  refine tendsto_nhds_unique ((tendsto_const_nhds.mul h).congr'
    (Eventually.of_forall fun n => ?_)) ((h.mul tendsto_const_nhds).const_smul _)
  rw [F.read_eq a (Packet.standard.valid t n)]
  let f : t.compact := ⟨_,Packet.standard.valid t n⟩
  ext x
  change F.grade.Γ (s.P d (F.smear a f (s.cut.core hd.le x))) =
    sign (F.parity a) • s.P d (F.smear a f (s.cut.core hd.le (F.grade.Γ x)))
  rw [← map_smul,← ContinuousLinearMap.mul_apply,(F.grade.energy d hd.le).eq,
    ContinuousLinearMap.mul_apply]
  congr 1
  have e : s.cut.core hd.le (F.grade.Γ x) = F.grade.core (s.cut.core hd.le x) :=
    Subtype.ext (DFunLike.congr_fun (F.grade.energy d hd.le).symm.eq x)
  rw [e]
  exact congrArg (fun y : D => (y : H)) (DFunLike.congr_fun (F.homogeneous a f)
    (s.cut.core hd.le x))

end Fields

/-! ## Finite time-frequency approximations on each unit interval

The polynomial coefficients in the finite sums below are Bernstein
weights. The SimpleEnergy interface only asks for bounded operator
coefficients. They need not be idempotents. The contractive sums
converge in operator norm to the actual compressed translations.
-/

namespace Bernstein
variable {j : ℕ} {A Q : H →L[ℂ] H}

def offset (A : Op) (j : ℕ) : Op := A - (↑(j:ℝ) : ℂ) • (1 : Op)

def step (A : Op) (j : ℕ) (h : ℝ) : Op :=
  timePhase (j+1) h • offset A j + timePhase j h • (1 - offset A j)

private theorem split_angle (ha : adj A = A) (hu : UnitInterval A j) (x : H) :
    let y := offset A j x
    0 ≤ (⟪y,x-y⟫_ℂ).re ∧ (⟪y,x-y⟫_ℂ).im = 0 := by
  let y := offset A j x
  have e : adj (offset A j) = offset A j := by
    rw [offset,map_sub,ha,map_smulₛₗ,Complex.conj_ofReal,show adj (1:Op) = 1 from ContinuousLinearMap.adjoint_id]
  have h : ⟪y,x⟫_ℂ = ⟪x,y⟫_ℂ := by
    have w := ContinuousLinearMap.adjoint_inner_left (offset A j) x x
    rw [e] at w
    exact w
  have sym : (⟪y,x⟫_ℂ).im = 0 := by
    have w : (⟪y,x⟫_ℂ).im = -(⟪x,y⟫_ℂ).im := inner_im_symm (𝕜 := ℂ) _ _
    rw [h] at w ⊢
    linarith
  let b : ℝ := 1/2
  have k : ‖y - (b:ℂ) • x‖ ≤ b * ‖x‖ := by
    have z := ContinuousLinearMap.le_of_opNorm_le _ hu x
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      Complex.ofReal_add,add_smul,← sub_sub] at z
    exact z
  have r := pow_le_pow_left₀ (norm_nonneg _) k 2
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,mul_pow] at r
  change ‖y‖^2 - 2 * ((b:ℂ)*⟪y,x⟫_ℂ).re + b^2 * ‖x‖^2 ≤ b^2 * ‖x‖^2 at r
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at r
  have w : (⟪y,y⟫_ℂ).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  change 0 ≤ (⟪y,x-y⟫_ℂ).re ∧ (⟪y,x-y⟫_ℂ).im = 0
  rw [inner_sub_right,Complex.sub_re,Complex.sub_im,w,sym]
  constructor
  · unfold b at r
    linarith
  · have a : (⟪y,y⟫_ℂ).im = -(⟪y,y⟫_ℂ).im := inner_im_symm (𝕜 := ℂ) _ _
    linarith

theorem step_contract (ha : adj A = A) (hu : UnitInterval A j) (h : ℝ) :
    ‖step A j h‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  let y := offset A j x
  let z := x - y
  let a := timePhase (j+1) h
  let b := timePhase j h
  have na : ‖a‖ = 1 := timePhase_norm _ _
  have nb : ‖b‖ = 1 := timePhase_norm _ _
  have p : 0 ≤ (⟪y,z⟫_ℂ).re ∧ (⟪y,z⟫_ℂ).im = 0 := split_angle ha hu x
  have e : (⟪y,z⟫_ℂ) = ↑(⟪y,z⟫_ℂ).re := Complex.ext rfl (by simp [p.2])
  have cross : (⟪a • y,b • z⟫_ℂ).re ≤ (⟪y,z⟫_ℂ).re := by
    rw [inner_smul_left,inner_smul_right]
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_mul,Complex.norm_conj,na,nb,one_mul,one_mul]
    exact le_of_eq (by conv_lhs => rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p.1])
  change ‖a • y + b • z‖ ≤ 1 * ‖x‖
  rw [one_mul,show x = y + z by unfold z; abel]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),norm_smul,norm_smul,na,nb,one_mul,one_mul]
  change ‖y‖^2 + 2 * (⟪a • y,b • z⟫_ℂ).re + ‖z‖^2 ≤ ‖y‖^2 + 2 * (⟪y,z⟫_ℂ).re + ‖z‖^2
  linarith

private theorem phase_deriv (z : ℝ) :
    HasDerivAt (timePhase z) (Complex.I * z) 0 := by
  have h := ((((hasDerivAt_id' (0:ℝ)).mul_const z).ofReal_comp).mul_const Complex.I).cexp
  change HasDerivAt (fun t : ℝ => Complex.exp ((↑(t*z) : ℂ) * Complex.I)) _ _
  simpa [mul_comm] using h

theorem step_deriv (A : Op) (j : ℕ) :
    HasDerivAt (step A j) (Complex.I • A) 0 := by
  have h := ((phase_deriv (j+1)).smul_const (offset A j)).add
    ((phase_deriv j).smul_const (1 - offset A j))
  have e : (Complex.I * (↑((j:ℝ)+1) : ℂ)) • offset A j +
      (Complex.I * (↑(j:ℝ) : ℂ)) • (1 - offset A j) = Complex.I • A := by
    unfold offset
    push_cast
    module
  rw [e] at h
  exact h


def finite (A Q : Op) (j : ℕ) : SimpleEnergy H j where
  size n := n + 1 + 1
  value n i := (j:ℝ) + (min i (n+1) : ℕ) / (↑(n+1 : ℕ) : ℝ)
  interval n i := by
    have h : (0:ℝ) < ↑(n+1 : ℕ) := by positivity
    have p : (↑(min i (n+1)) : ℝ) ≤ ↑(n+1 : ℕ) := by exact_mod_cast min_le_right i (n+1)
    exact ⟨le_add_of_nonneg_right (by positivity), add_le_add_left ((div_le_one h).mpr p) _⟩
  proj n i := offset A j ^ i * ((1 : Op) - offset A j) ^ (n+1-i) * (n+1).choose i * Q

private theorem powers (t : ℝ) {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) (j : ℕ) :
    timePhase (j+1) (t/n) ^ i * timePhase j (t/n) ^ (n-i) =
      timePhase ((j:ℝ) + (i:ℝ)/n) t := by
  unfold timePhase
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast [Nat.cast_sub hi]
  field_simp
  ring

omit [CompleteSpace H] in
theorem expansion (A Q : Op) (j n : ℕ) (t : ℝ) :
    (finite A Q j).wave n t = step A j (t / (↑(n+1 : ℕ) : ℝ)) ^ (n+1) * Q := by
  let h := t / (↑(n+1 : ℕ) : ℝ)
  have comm : Commute (timePhase (j+1) h • offset A j)
      (timePhase j h • ((1:Op) - offset A j)) := by
    change _ * _ = _ * _
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_comm,
      mul_sub,sub_mul,mul_one,one_mul]
  rw [step,comm.add_pow,Finset.sum_mul,SimpleEnergy.wave]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n+1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [finite,min_eq_left hi',smul_pow,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm (timePhase (j:ℝ) h ^ _)]
  exact congrArg (fun z : ℂ => z • (offset A j ^ i * ((1:Op) - offset A j) ^ (n+1-i) *
    (n+1).choose i * Q)) (powers t (Nat.succ_pos n) hi' j).symm


variable {V : ℝ → H →L[ℂ] H}

omit [CompleteSpace H] in
private theorem telescoping (hv : V 0 = Q) (hg : ∀ x y, V (x+y) = V x * V y)
    (hc : ∀ x, ‖V x‖ ≤ 1) (B : Op) (hb : ‖B‖ ≤ 1) (h : ℝ) (n : ℕ) :
    ‖B ^ n * Q - V (n*h)‖ ≤ n * ‖B * Q - V h‖ := by
  induction n with
  | zero => simp [hv]
  | succ n ih =>
    have fixed : Q * V (n*h) = V (n*h) := by rw [← hv,← hg,zero_add]
    have e : B ^ (n+1) * Q - V ((↑(n+1:ℕ):ℝ)*h) =
        B * (B^n * Q - V (n*h)) + (B*Q - V h) * V (n*h) := by
      rw [pow_succ',mul_assoc,Nat.cast_add,Nat.cast_one,add_comm (n:ℝ),add_mul,
        one_mul,hg,mul_sub,sub_mul,mul_assoc B Q,fixed]
      abel
    rw [e,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)).trans ih)
      ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hc _))))

theorem convergence (ha : adj A = A) (hu : UnitInterval A j)
    (hv : V 0 = Q) (hg : ∀ x y, V (x+y) = V x * V y)
    (hc : ∀ x, ‖V x‖ ≤ 1) (hd : HasDerivAt V (Complex.I • (A * Q)) 0)
    (t : ℝ) : Tendsto (fun n => (finite A Q j).wave n t) atTop (𝓝 (V t)) := by
  have h := ((step_deriv A j).mul_const Q).sub hd
  rw [smul_mul_assoc,sub_self] at h
  have rem := hasDerivAt_iff_isLittleO.mp h
  have hz : step A j 0 = 1 := by simp [step,timePhase]
  simp only [hz,hv,one_mul,sub_self,smul_zero,sub_zero] at rem
  have seq : Tendsto (fun n : ℕ => t / (↑(n+1:ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / (1+‖t‖) := by positivity
  filter_upwards [seq.eventually (rem.bound he)] with n hn
  let N : ℝ := ↑(n+1 : ℕ)
  have hp : 0 < N := by unfold N; positivity
  let z := t / N
  have ez : N * z = t := mul_div_cancel₀ t hp.ne'
  have r := telescoping hv hg hc _ (step_contract ha hu z) z (n+1)
  rw [dist_eq_norm,expansion]
  rw [ez] at r
  apply lt_of_le_of_lt (r.trans (mul_le_mul_of_nonneg_left hn hp.le))
  have hz' : N * ‖z‖ = ‖t‖ := by
    simpa only [norm_mul,Real.norm_eq_abs,abs_of_pos hp] using congrArg norm ez
  calc
    N * (ε / (1+‖t‖) * ‖z‖) = ε / (1+‖t‖) * ‖t‖ := by rw [mul_left_comm,hz']
    _ < ε / (1+‖t‖) * (1+‖t‖) := mul_lt_mul_of_pos_left (by linarith) he
    _ = ε := div_mul_cancel₀ _ (by positivity)

def group (ha : adj A = A) (hu : UnitInterval A j)
    (hv : V 0 = Q) (hg : ∀ x y, V (x+y) = V x * V y)
    (hc : ∀ x, ‖V x‖ ≤ 1) (hd : HasDerivAt V (Complex.I • (A * Q)) 0) :
    IntervalGroup H j where
  toSimpleEnergy := finite A Q j
  actual := V
  realize := convergence ha hu hv hg hc hd
  contract n t := by
    have hq : ‖Q‖ ≤ 1 := hv ▸ hc 0
    rw [expansion]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hq).trans
      ((norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_one₀ (norm_nonneg _)
        (step_contract ha hu _))))

end Bernstein


namespace Sector
variable (s : Sector D)

theorem flow_self (j : ℕ) : adj (s.flow j) = s.flow j := by
  let B := s.HP ((j:ℝ)+1) * s.panel j
  have col (x : H) : B x = (s.energy ⟨s.panel j x,s.panel_core j x⟩ : H) := by
    unfold B
    rw [ContinuousLinearMap.mul_apply,s.HP_apply (by positivity)]
    exact congrArg (fun y : D => (s.energy y : H))
      (Subtype.ext (DFunLike.congr_fun (s.panel_high j le_rfl).1 x))
  have fix (x : H) : s.panel j (B x) = B x := by
    rw [col,s.panel_reduce]
    exact congrArg (fun y : D => (s.energy y : H))
      (Subtype.ext (DFunLike.congr_fun (s.panel_idem j) x))
  have ht : adj B = B := by
    ext x
    apply ext_inner_left ℂ
    intro y
    have h : ∀ u v : H, ⟪s.panel j u,v⟫_ℂ = ⟪u,s.panel j v⟫_ℂ := by
      intro u v
      simpa only [s.panel_self] using ContinuousLinearMap.adjoint_inner_left (s.panel j) v u
    rw [ContinuousLinearMap.adjoint_inner_right,← fix y,h,← fix x,← h y,col,col]
    exact s.symmetry ⟨s.panel j y,s.panel_core j y⟩ ⟨s.panel j x,s.panel_core j x⟩
  rw [flow,map_add,map_sub,ht,map_smulₛₗ,map_smulₛₗ,Complex.conj_ofReal,
    s.panel_self,show adj (1:Op) = 1 from ContinuousLinearMap.adjoint_id]

end Sector

namespace Motion
variable (m : Motion s)

private theorem adj_mul (A B : Op) : adj (A * B) = adj B * adj A :=
  ContinuousLinearMap.adjoint_comp A B

private theorem cut_self (s : Sector D) {d : ℝ} (hd : 0 < d) : adj (s.P d) = s.P d := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,s.cut.hermitian d hd.le]

private theorem cut_action {d : ℝ} (hd : 0 < d) (x : X) :
    s.P d * m.U x = m.U x * s.P d := by
  have r (z : X) : s.P d * m.U z * s.P d = m.U z * s.P d := by
    have hr : s.P d * (m.tr d).R z = m.U z * s.P d := ContinuousLinearMap.ext (m.right d hd z)
    rw [mul_assoc,← hr,← mul_assoc,show s.P d * s.P d = s.P d from
      ContinuousLinearMap.ext (s.cut.idem d hd.le)]
  have a := congrArg (fun T : Op => adj T) (r (-x))
  simp only [adj_mul,cut_self s hd,m.unitary,neg_neg,← mul_assoc] at a
  rw [r] at a
  exact a.symm

theorem panel_action (j : ℕ) (x : X) :
    s.panel j * m.U x = m.U x * s.panel j := by
  rw [Sector.panel,sub_mul,mul_sub,m.cut_action (by positivity)]
  unfold Sector.lower
  split
  · rw [zero_mul,mul_zero]
  · rename_i hj
    rw [m.cut_action (by exact_mod_cast Nat.pos_of_ne_zero hj)]

private theorem cut_left {d : ℝ} (hd : 0 < d) (x : X) :
    (m.tr d).L x * s.P d = s.P d * m.U (-x) := by
  have h : s.P d * adj ((m.tr d).L x) = m.U x * s.P d := ContinuousLinearMap.ext (m.left d hd x)
  have a := congrArg (fun T : Op => adj T) h
  simpa only [adj_mul,cut_self s hd,m.unitary,ContinuousLinearMap.adjoint_adjoint] using a

def band (j : ℕ) (t : ℝ) : Op := s.panel j * m.U (-(t • basis 0))

theorem band_zero (j : ℕ) : m.band j 0 = s.panel j := by
  rw [band,zero_smul,neg_zero,m.zero,mul_one]

theorem band_add (j : ℕ) (t u : ℝ) : m.band j (t+u) = m.band j t * m.band j u := by
  rw [band,band,band,add_smul,neg_add,m.add,← mul_assoc,← mul_assoc,
    mul_assoc (s.panel j) (m.U _) (s.panel j),← m.panel_action,← mul_assoc,s.panel_idem]

theorem band_at (j : ℕ) {d : ℝ} (h : (j:ℝ)+1 ≤ d) (t : ℝ) :
    m.band j t = (m.tr d).L (t • basis 0) * s.panel j := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity) h
  rw [band,m.panel_action]
  calc
    _ = m.U (-(t • basis 0)) * (s.P d * s.panel j) := by rw [(s.panel_high j h).1]
    _ = _ := by rw [← mul_assoc,← m.cut_action hd,← m.cut_left hd,mul_assoc,(s.panel_high j h).1]

theorem band_contract (j : ℕ) (t : ℝ) : ‖m.band j t‖ ≤ 1 := by
  rw [m.band_at j le_rfl]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (s.panel_contract j)).trans ((m.tr _).normL _))

theorem band_deriv (g : Generators m) (j : ℕ) :
    HasDerivAt (m.band j) (Complex.I • (s.flow j * s.panel j)) 0 := by
  let d := (j:ℝ)+1
  have hd : 0 < d := by unfold d; positivity
  have h := g.left d hd 0
  rw [g.time,show s.right hd.le s.Hamiltonian = s.HP d by rw [Sector.HP,dif_pos hd.le]] at h
  unfold HasLineDerivAt at h
  have e : s.flow j * s.panel j = s.HP d * s.panel j := by
    rw [Sector.flow,add_mul,sub_mul,mul_assoc (s.HP _),smul_mul_assoc,
      smul_mul_assoc,one_mul,s.panel_idem,add_sub_cancel]
  have f : m.band j = fun t => (m.tr d).L (t • basis 0) * s.panel j :=
    funext (m.band_at j le_rfl)
  rw [f,e]
  simpa only [zero_add,smul_mul_assoc] using h.mul_const (s.panel j)

end Motion


namespace Chart
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (a : Chart Y) (m : Motion s) (A : Point s)

theorem ambient (j k : ℕ) (u : Y) :
    a.matrix m A j k u =
      s.panel j * m.U (-(a.eval u)) * A.block (cap j k) * (m.U (a.eval u) * s.panel k) := by
  let d := cap j k
  have hd : 0 < d := cap_pos j k
  have hj : (j:ℝ)+1 ≤ d := by unfold d cap; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk : (k:ℝ)+1 ≤ d := by unfold d cap; linarith [Nat.cast_nonneg (α := ℝ) j]
  let x := a.eval u
  have support : A.block d = s.P d * (A.block d * s.P d) := A.restrict hd le_rfl
  have L : s.panel j * (m.tr d).L x * s.P d = s.panel j * m.U (-x) := by
    rw [mul_assoc,m.cut_left hd,← mul_assoc,(s.panel_high j hj).2]
  have R : s.P d * (m.tr d).R x * s.panel k = m.U x * s.panel k := by
    have r : s.P d * (m.tr d).R x = m.U x * s.P d := ContinuousLinearMap.ext (m.right d hd x)
    rw [r,mul_assoc,(s.panel_high k hk).1]
  change s.panel j * ((m.tr d).L x * A.block d * (m.tr d).R x) * s.panel k = _
  calc
    _ = (s.panel j * (m.tr d).L x * s.P d) * A.block d *
        (s.P d * (m.tr d).R x * s.panel k) := by
      conv_lhs => rw [support]
      simp only [mul_assoc]
    _ = _ := by rw [L,R]

theorem transport (j k : ℕ) (u : Y) (t : ℝ) :
    a.matrix m A j k (u + t • a.axis) =
      m.band j t * a.matrix m A j k u * m.band k (-t) := by
  have l : m.band j t * (s.panel j * m.U (-(a.eval u))) =
      s.panel j * (m.U (-(t • basis 0)) * m.U (-(a.eval u))) := by
    rw [Motion.band,← mul_assoc,mul_assoc (s.panel j) _ (s.panel j),
      ← m.panel_action,← mul_assoc,s.panel_idem,mul_assoc]
  have r : (m.U (a.eval u) * s.panel k) * m.band k (-t) =
      (m.U (a.eval u) * m.U (t • basis 0)) * s.panel k := by
    rw [Motion.band,neg_smul,neg_neg,mul_assoc,← mul_assoc (s.panel k),s.panel_idem,
      m.panel_action,mul_assoc]
  rw [ambient,ambient,a.advance,neg_add_rev,m.add,m.add,
    ← mul_assoc (m.band j t),← mul_assoc (m.band j t),l,
    mul_assoc _ (m.U (a.eval u) * s.panel k),r]

end Chart

namespace Temporal

theorem transport (m : Motion s) (A : Point s) (j k : ℕ) (t : ℝ) :
    matrix m A j k t = m.band j t * matrix m A j k 0 * m.band k (-t) := by
  simpa only [Chart.time,smul_eq_mul,mul_one,zero_add,matrix] using
    Chart.time.transport m A j k 0 t

end Temporal


namespace Temporal

/-- A single family of interval groups works for every point form.
Neither a simple-spectrum hypothesis nor a choice of energy measure
on H occurs in the construction. -/
def group (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (j : ℕ) : IntervalGroup H j :=
  Bernstein.group (s.flow_self j) (s.unit_interval pos j) (m.band_zero j)
    (m.band_add j) (m.band_contract j) (m.band_deriv g j)

theorem spectral (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) : (field g pos A).Spectral :=
  ⟨group g pos,transport m A⟩

end Temporal

namespace Temporal

variable (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)

/-- A time field at an arbitrary fixed spacetime origin. In particular
the spatial entries may be chosen independently for different fields. -/
def atPoint (A : Point s) (x : X) : TimeField s.pieces A.order (cost A) where
  nonneg := Chart.cost_nonneg A
  smear := (Chart.line x).smear g pos A
  flow := s.flow
  unit := s.unit_interval pos
  block := (Chart.line x).matrix m A
  cont := (Chart.line x).continuous m A
  point := (Chart.line x).point m A
  derivative := (Chart.line x).derivative m A g
  resolve := (Chart.line x).resolves g pos A

theorem atPoint_spectral (A : Point s) (x : X) : (atPoint g pos A x).Spectral := by
  refine ⟨group g pos,fun j k t => ?_⟩
  change (Chart.line x).matrix m A j k t =
    m.band j t * (Chart.line x).matrix m A j k 0 * m.band k (-t)
  simpa only [Chart.line,smul_eq_mul,mul_one,zero_add] using
    (Chart.line x).transport m A j k 0 t

end Temporal



/-! ## Hilbert adjoints and the closed field graph -/

namespace Ops
variable (A : Ops D)

private theorem adjoint_graph (T : H →ₗ.[ℂ] H) (h : Dense (T.domain : Set H)) (p : H × H) :
    p ∈ T.adjoint.graph ↔ ∀ u : T.domain, ⟪p.2,(u:H)⟫_ℂ = ⟪p.1,T u⟫_ℂ := by
  constructor
  · intro hp
    obtain ⟨v,hv,hp'⟩ := T.adjoint.mem_graph_iff.mp hp
    rw [← hv,← hp']
    exact LinearPMap.adjoint_isFormalAdjoint h v
  intro he
  have hv := T.mem_adjoint_domain_of_exists p.1 ⟨p.2,he⟩
  exact T.adjoint.mem_graph_iff.mpr ⟨⟨p.1,hv⟩,rfl,LinearPMap.adjoint_apply_eq h _ he⟩

theorem adjoint_closed (hd : Dense (D : Set H)) : A.unbounded.adjoint.IsClosed := by
  apply isClosed_of_closure_subset
  intro p hp
  apply (adjoint_graph A.unbounded hd p).mpr
  intro u
  have hc : IsClosed {q : H × H | ⟪q.2,(u:H)⟫_ℂ = ⟪q.1,A.unbounded u⟫_ℂ} :=
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  exact closure_minimal (fun q hq => (adjoint_graph A.unbounded hd q).mp hq u) hc hp

theorem adjoint_dense (hd : Dense (D : Set H)) :
    Dense (A.unbounded.adjoint.domain : Set H) := by
  have h := (A.dagger.closed hd).2.2
  rw [A.involution] at h
  exact hd.mono (A.dagger.unbounded.le_closure.trans h).1

theorem closure_adjoint (hd : Dense (D : Set H)) :
    A.unbounded.closure.adjoint = A.unbounded.adjoint := by
  have hd' : Dense (A.unbounded.closure.domain : Set H) := hd.mono A.unbounded.le_closure.1
  apply LinearPMap.eq_of_eq_graph
  ext p
  rw [adjoint_graph _ hd',adjoint_graph _ hd]
  constructor
  · intro h u
    have a := LinearPMap.le_graph_of_le A.unbounded.le_closure (A.unbounded.mem_graph u)
    obtain ⟨w,hw,he⟩ := A.unbounded.closure.mem_graph_iff.mp a
    simpa only [hw,he] using h w
  intro h u
  have hc : IsClosed {q : H × H | ⟪p.2,q.1⟫_ℂ = ⟪p.1,q.2⟫_ℂ} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  have he := A.unbounded.closure.mem_graph u
  rw [← (A.closable hd).graph_closure_eq_closure_graph] at he
  refine closure_minimal ?_ hc he
  intro q hq
  obtain ⟨w,rfl⟩ := A.unbounded.mem_graph_iff'.mp hq
  exact h w

/-- The closure equals the full double Hilbert adjoint. The common
core representative of the conjugate field need only be a restriction
of the first adjoint. -/
theorem double_adjoint (hd : Dense (D : Set H)) :
    A.unbounded.adjoint.adjoint = A.unbounded.closure := by
  have hd' : Dense (A.unbounded.closure.domain : Set H) := hd.mono A.unbounded.le_closure.1
  have ha := A.adjoint_dense hd
  have low : A.unbounded.closure ≤ A.unbounded.adjoint.adjoint := by
    have h := LinearPMap.adjoint_isFormalAdjoint hd'
    rw [A.closure_adjoint hd] at h
    exact h.le_adjoint ha
  refine le_antisymm (LinearPMap.le_of_le_graph ?_) low
  rw [← A.closedGraph_eq hd]
  intro z hz
  let p := A.graphProjection z
  let a := z.1 - p.1
  let b := z.2 - p.2
  have hp : p ∈ A.closedGraph := A.project_mem z
  have hq : (b,-a) ∈ A.unbounded.adjoint.graph := by
    apply (adjoint_graph _ hd _).mpr
    intro u
    have e := A.project_pair z ((u:H),A.unbounded u)
    rw [A.project_fix ((u:H),A.unbounded u) (A.on_graph u)] at e
    change ⟪p.1,(u:H)⟫_ℂ + ⟪p.2,A.unbounded u⟫_ℂ =
      ⟪z.1,(u:H)⟫_ℂ + ⟪z.2,A.unbounded u⟫_ℂ at e
    change ⟪-a,(u:H)⟫_ℂ = ⟪b,A.unbounded u⟫_ℂ
    unfold a b
    rw [inner_neg_left,inner_sub_left,inner_sub_left,neg_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using e)
  have hp' := hp
  rw [A.closedGraph_eq hd] at hp'
  have diff : (a,b) ∈ A.unbounded.adjoint.adjoint.graph :=
    A.unbounded.adjoint.adjoint.graph.sub_mem hz (LinearPMap.le_graph_of_le low hp')
  obtain ⟨y,hy,hv⟩ := A.unbounded.adjoint.mem_graph_iff.mp hq
  have r := (adjoint_graph _ ha _).mp diff y
  change (y:H) = b at hy
  change A.unbounded.adjoint y = -a at hv
  change ⟪b,(y:H)⟫_ℂ = ⟪a,A.unbounded.adjoint y⟫_ℂ at r
  rw [hy,hv,inner_neg_right] at r
  have re := congrArg Complex.re r
  have sq (u : H) : (⟪u,u⟫_ℂ).re = ‖u‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [Complex.neg_re,sq,sq] at re
  have ea : ‖a‖ = 0 := by nlinarith [sq_nonneg ‖b‖]
  have eb : ‖b‖ = 0 := by nlinarith [sq_nonneg ‖a‖]
  have e : z = p := Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp ea))
    (sub_eq_zero.mp (norm_eq_zero.mp eb))
  exact e.symm ▸ hp

end Ops

namespace Ops
variable (A B : Ops D)

/-- The four bounded coordinates detect exactly the graph, including
vectors outside the initial common core. -/
theorem corner_fixed (x y : H) :
    (x,y) ∈ A.closedGraph ↔
      A.corner false false x + A.corner false true y = x ∧
      A.corner true false x + A.corner true true y = y := by
  have split : A.graphProjection (x,y) =
      A.graphProjection (enter false x) + A.graphProjection (enter true y) := by
    rw [← map_add]
    simp [enter]
  constructor
  · intro h
    have h' := A.project_fix _ h
    rw [split] at h'
    exact ⟨congrArg Prod.fst h',congrArg Prod.snd h'⟩
  · rintro ⟨h,k⟩
    have e : A.graphProjection (x,y) = (x,y) := by
      rw [split]
      exact Prod.ext h k
    exact e ▸ A.project_mem (x,y)

omit [CompleteSpace H] in
private theorem unique_value (hd : Dense (D : Set H)) (x : D) {y : H}
    (h : ((x : H),y) ∈ A.closedGraph) : y = (A.act x : H) := by
  apply ext_inner_left ℂ
  intro z
  let E := {z : H | ⟪z,y⟫_ℂ = ⟪z,(A.act x : H)⟫_ℂ}
  have hc : IsClosed E := isClosed_eq (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const)
  refine closure_minimal ?_ hc (hd z)
  intro u hu
  exact (A.dual_on_graph ⟨u,hu⟩ _ _ h).trans
    (A.dual_on_graph ⟨u,hu⟩ _ _ (A.on_graph x)).symm

private theorem preserve_signed {R : Op} (p : Bool)
    (h : ∀ k l : Bool, R * B.corner k l =
      sign (p && (k != l)) • (B.corner k l * R)) :
    B.Preserves R (sign p • R) := by
  rintro ⟨x,y⟩ hy
  obtain ⟨hx,hy'⟩ := (B.corner_fixed x y).mp hy
  have e (k l : Bool) (z : H) : R (B.corner k l z) =
      sign (p && (k != l)) • B.corner k l (R z) := DFunLike.congr_fun (h k l) z
  have f := congrArg R hx
  have g := congrArg R hy'
  rw [map_add,e,e] at f g
  apply (B.corner_fixed _ _).mpr
  change B.corner false false (R x) + B.corner false true (sign p • R y) = R x ∧
    B.corner true false (R x) + B.corner true true (sign p • R y) = sign p • R y
  cases p
  · simpa [sign] using And.intro f g
  · simpa [sign,add_comm] using And.intro f (congrArg Neg.neg g)

set_option maxHeartbeats 1300000 in
/-- Strong generator locality implies the graded identity of unbounded
products on their common core. The converse is not used. -/
theorem core_local (hd : Dense (D : Set H)) (p q : Bool)
    (h : ∀ i j k l : Bool, A.corner i j * B.corner k l =
      sign (Fields.cornerParity p i j && Fields.cornerParity q k l) •
        (B.corner k l * A.corner i j)) :
    A.act * B.act = sign (p && q) • (B.act * A.act) := by
  let σ (i j : Bool) := sign ((p && q) && (i != j))
  have move (i j : Bool) (u : D) :
      (A.corner i j u,σ i j • A.corner i j (B.act u)) ∈ B.closedGraph := by
    have hp : B.Preserves (A.corner i j) (σ i j • A.corner i j) := by
      apply B.preserve_signed
      intro k l
      rw [h]
      have eq : (Fields.cornerParity p i j && Fields.cornerParity q k l) =
          (((p && q) && (i != j)) && (k != l)) := by
        unfold Fields.cornerParity
        simp only [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
      rw [eq]
    simpa only [ContinuousLinearMap.smul_apply] using hp _ (B.on_graph u)
  apply LinearMap.ext
  intro u
  obtain ⟨h₀,h₁⟩ := (A.corner_fixed _ _).mp (A.on_graph u)
  have row (i : Bool) (z : D) (eq : A.corner i false u +
      A.corner i true (A.act u) = (z : H)) :
      σ i false • A.corner i false (B.act u) +
      σ i true • A.corner i true (B.act (A.act u)) = (B.act z : H) := by
    apply B.unique_value hd z
    have v := B.closedGraph.add_mem (move i false u) (move i true (A.act u))
    rw [Prod.mk_add_mk,eq] at v
    exact v
  have f := row false u h₀
  have e := row true (A.act u) h₁
  apply Subtype.ext
  apply Eq.symm
  apply A.unique_value hd (B.act u)
  apply (A.corner_fixed _ _).mpr
  change A.corner false false (B.act u) +
      A.corner false true (sign (p && q) • (B.act (A.act u) : H)) = (B.act u : H) ∧
    A.corner true false (B.act u) + A.corner true true (sign (p && q) • (B.act (A.act u) : H)) =
      sign (p && q) • (B.act (A.act u) : H)
  cases hp : p && q
  · simpa [σ,hp,sign] using And.intro f e
  · simpa [σ,hp,sign,add_comm] using And.intro f (congrArg Neg.neg e)

end Ops


/-! ## The regular form determined by finite-energy matrix elements

The two-cut estimate alone controls only the union of the energy
bands. We give its canonical extension by an absolutely summable
double series. This construction makes no continuity assumption on an
arbitrary algebraic extension of the input form outside that union.
-/

namespace Sector
variable (s : Sector D)

theorem trunc_cut {n : ℕ} (hn : 0 < n) (u : D) :
    s.trunc n u = s.cut.core (Nat.cast_nonneg (α := ℝ) n) u := by
  apply Subtype.ext
  simp only [trunc,Submodule.coe_sum,part,s.panels_sum,lower,if_neg hn.ne']
  rfl

theorem trunc_fixed {d : ℝ} (hd : 0 ≤ d) {u : D} (hu : s.P d u = (u : H)) :
    ∀ᶠ n in atTop, s.trunc n u = u := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop d)] with n hn
  have e : 0 < n := by exact_mod_cast hd.trans_lt hn
  rw [s.trunc_cut e]
  exact Subtype.ext ((congrArg (s.P n) hu.symm).trans ((s.nest hd hn.le _).trans hu))

def weight (u : D) (r j : ℕ) := (1+(j:ℝ))^r * ‖s.panel j u‖

theorem weight_pos (u : D) (r : ℕ) : 0 ≤ s.weight u r := by
  intro j
  change 0 ≤ (1+(j:ℝ))^r * ‖s.panel j u‖
  positivity

theorem weight_sum (u : D) (r : ℕ) : Summable (s.weight u r) := by
  have hp : 0 ≤ s.pieces.p (r+2) u := apply_nonneg _ _
  apply summable_of_sum_range_le (c := 2 * s.pieces.p (r+2) u) (s.weight_pos u r)
  intro n
  refine (Finset.sum_le_sum ?_).trans (band_series hp n)
  intro j _
  have h := s.pieces.dom (r+2) j u
  change (1+(j:ℝ))^(r+2) * ‖s.panel j u‖ ≤ _ at h
  rw [weight,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  rw [pow_add,mul_right_comm] at h
  exact h

end Sector

namespace Point
variable (A : Point s)

def parts (u v : D) (p : ℕ × ℕ) :=
  A.form (s.part p.1 u) (s.part p.2 v)

def majorant (u v : D) (p : ℕ × ℕ) :=
  Chart.cost A * (s.weight u A.order p.1 * s.weight v A.order p.2)

theorem majorant_sum (u v : D) : Summable (A.majorant u v) :=
  ((s.weight_sum u A.order).mul_of_nonneg (s.weight_sum v A.order)
    (s.weight_pos u A.order) (s.weight_pos v A.order)).mul_left _

theorem majorant_pos (u v : D) (p : ℕ × ℕ) : 0 ≤ A.majorant u v p :=
  mul_nonneg (Chart.cost_nonneg A)
    (mul_nonneg (s.weight_pos u A.order _) (s.weight_pos v A.order _))

theorem parts_le (u v : D) (p : ℕ × ℕ) :
    ‖A.parts u v p‖ ≤ A.majorant u v p := by
  obtain ⟨j,k⟩ := p
  let d := Chart.cap j k
  have hd : 0 < d := Chart.cap_pos j k
  have hj : (j:ℝ)+1 ≤ d := by unfold d Chart.cap; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk : (k:ℝ)+1 ≤ d := by unfold d Chart.cap; linarith [Nat.cast_nonneg (α := ℝ) j]
  have e : 1+d ≤ 2*((1+(j:ℝ))*(1+(k:ℝ))) := by
    unfold d Chart.cap
    nlinarith [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) k]
  have b := A.poly d hd (s.part j u) (s.part k v)
    (DFunLike.congr_fun (s.panel_high j hj).1 (u : H))
    (DFunLike.congr_fun (s.panel_high k hk).1 (v : H))
  refine b.trans (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e A.order) A.nonneg)
    (norm_nonneg _)) (norm_nonneg _)) ?_)
  change A.cost * (2*((1+(j:ℝ))*(1+(k:ℝ))))^A.order * ‖s.panel j u‖ * ‖s.panel k v‖ ≤
    Chart.cost A * (s.weight u A.order j * s.weight v A.order k)
  rw [mul_pow,mul_pow,Chart.cost,Sector.weight,Sector.weight]
  exact le_of_eq (by ring)

theorem parts_sum (u v : D) : Summable (A.parts u v) :=
  Summable.of_norm_bounded (A.majorant u v) (A.majorant_sum u v) (A.parts_le u v)

private theorem squares :
    Tendsto (fun n : ℕ => Finset.range n ×ˢ Finset.range n) atTop atTop := by
  apply tendsto_atTop.2
  intro f
  filter_upwards [eventually_gt_atTop (f.sup Prod.fst + f.sup Prod.snd)] with n hn
  intro p hp
  rw [Finset.mem_product,Finset.mem_range,Finset.mem_range]
  exact ⟨lt_of_le_of_lt ((Finset.le_sup (f := Prod.fst) hp).trans (Nat.le_add_right _ _)) hn,
    lt_of_le_of_lt ((Finset.le_sup (f := Prod.snd) hp).trans (Nat.le_add_left _ _)) hn⟩

theorem rectangular (u v : D) (n : ℕ) :
    A.form (s.trunc n u) (s.trunc n v) =
      ∑ p ∈ Finset.range n ×ˢ Finset.range n, A.parts u v p := by
  simp only [Sector.trunc,Finset.sum_product,parts,map_sum,LinearMap.sum_apply]
  rw [Finset.sum_comm]

theorem partial_limit (u v : D) :
    Tendsto (fun n => A.form (s.trunc n u) (s.trunc n v)) atTop (𝓝 (∑' p, A.parts u v p)) :=
  ((A.parts_sum u v).hasSum.comp squares).congr fun n => (A.rectangular u v n).symm


private theorem part_add (u v : D) (k : ℕ) :
    s.part k (u+v) = s.part k u + s.part k v :=
  Subtype.ext (map_add (s.panel k) (u:H) (v:H))

private theorem part_scale (z : ℂ) (u : D) (k : ℕ) :
    s.part k (z • u) = z • s.part k u :=
  Subtype.ext (map_smul (s.panel k) z (u:H))

def regularForm : D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ where
  toFun u :=
    { toFun v := ∑' p, A.parts u v p
      map_add' v w := by
        rw [← (A.parts_sum u v).tsum_add (A.parts_sum u w)]
        apply tsum_congr
        intro p
        simp only [parts,part_add,map_add]
      map_smul' z v := by
        change (∑' p, A.parts u (z • v) p) = z * ∑' p, A.parts u v p
        rw [← tsum_mul_left]
        apply tsum_congr
        intro p
        simp only [parts,part_scale,map_smul,smul_eq_mul] }
  map_add' u v := by
    ext w
    change (∑' p, A.parts (u+v) w p) = (∑' p, A.parts u w p) + ∑' p, A.parts v w p
    rw [← (A.parts_sum u w).tsum_add (A.parts_sum v w)]
    apply tsum_congr
    intro p
    simp only [parts,part_add,map_add,LinearMap.add_apply]
  map_smul' z u := by
    ext v
    change (∑' p, A.parts (z • u) v p) = conj z * ∑' p, A.parts u v p
    rw [← tsum_mul_left]
    apply tsum_congr
    intro p
    simp only [parts,part_scale,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]

theorem regular_fixed {d : ℝ} (hd : 0 ≤ d) {u v : D}
    (hu : s.P d u = (u : H)) (hv : s.P d v = (v : H)) :
    A.regularForm u v = A.form u v := by
  refine tendsto_nhds_unique (A.partial_limit u v) (tendsto_const_nhds.congr' ?_)
  filter_upwards [s.trunc_fixed hd hu,s.trunc_fixed hd hv] with n a b
  rw [a,b]

def regular : Point s where
  form := A.regularForm
  cost := A.cost
  order := A.order
  nonneg := A.nonneg
  poly d hd u v hu hv := by
    rw [A.regular_fixed hd.le hu hv]
    exact A.poly d hd u v hu hv

theorem regular_block (d : ℝ) : A.regular.block d = A.block d := by
  by_cases hd : 0 < d
  · ext y
    apply ext_inner_left ℂ
    intro x
    rw [A.regular.matrix hd,A.matrix hd]
    exact A.regular_fixed hd.le (s.cut.core_fixed hd.le x) (s.cut.core_fixed hd.le y)
  · rw [block,block,dif_neg hd,dif_neg hd]

theorem regular_dual {A B : Point s} (pair : ∀ u v : D, B.form u v = conj (A.form v u))
    (u v : D) : B.regular.form u v = conj (A.regular.form v u) := by
  have h := (continuous_star.tendsto _).comp (A.partial_limit v u)
  exact tendsto_nhds_unique (B.partial_limit u v) (h.congr fun n => (pair _ _).symm)

end Point


namespace Motion
variable (m : Motion s)

theorem unit_norm (x : X) (u : H) : ‖m.U x u‖ = ‖u‖ := by
  have h : ⟪m.U x u,m.U x u⟫_ℂ = ⟪u,u⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,m.unitary,← ContinuousLinearMap.mul_apply,
      ← m.add,neg_add_cancel,m.zero,ContinuousLinearMap.one_apply]
  have r := congrArg Complex.re h
  have p (v : H) : (⟪v,v⟫_ℂ).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [p,p] at r
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp r

theorem part (x : X) (u : D) (j : ℕ) :
    s.part j (m.move x u) = m.move x (s.part j u) :=
  Subtype.ext (DFunLike.congr_fun (m.panel_action j x) (u:H))

end Motion

namespace Point
variable (A : Point s) (m : Motion s) (u v : D)

theorem majorant_move (p : ℕ × ℕ) (x : X) :
    ‖A.parts (m.move x u) (m.move x v) p‖ ≤ A.majorant u v p := by
  have eq (w : D) (j : ℕ) : s.weight (m.move x w) A.order j = s.weight w A.order j := by
    have h : s.panel j (m.move x w) = m.U x (s.panel j w) :=
      DFunLike.congr_fun (m.panel_action j x) (w:H)
    rw [Sector.weight,h,m.unit_norm,Sector.weight]
  apply (A.parts_le (m.move x u) (m.move x v) p).trans
  rw [majorant,eq,eq]
  exact le_rfl

theorem parts_continuous (p : ℕ × ℕ) :
    Continuous (fun x => A.parts (m.move x u) (m.move x v) p) := by
  have h : (fun x => A.parts (m.move x u) (m.move x v) p) =
      fun x => ⟪(s.part p.1 u : H),
        Chart.spacetime.matrix m A p.1 p.2 x (s.part p.2 v)⟫_ℂ := by
    funext x
    rw [parts,m.part,m.part,Chart.shell_orbit Chart.spacetime m A
      (s.part_mem _ u) (s.part_mem _ v)]
    rfl
  rw [h]
  exact continuous_const.inner ((Chart.spacetime.continuous m A p.1 p.2).clm_apply continuous_const)

theorem regular_continuous :
    Continuous (fun x => A.regular.form (m.move x u) (m.move x v)) :=
  continuous_tsum (A.parts_continuous m u v) (A.majorant_sum u v)
    (A.majorant_move m u v)

theorem regular_bound (x : X) :
    ‖A.regular.form (m.move x u) (m.move x v)‖ ≤ ∑' p, A.majorant u v p := by
  have h : Summable (fun p => ‖A.parts (m.move x u) (m.move x v) p‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => A.majorant_move m u v p x)
      (A.majorant_sum u v)
  exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum
    (fun p => A.majorant_move m u v p x) (A.majorant_sum u v))

end Point

namespace Chart
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  [Measure.IsAddHaarMeasure (volume : Measure Y)]
  (a : Chart Y) (m : Motion s) (A : Point s)

theorem weak_integrable (f : 𝓢(Y, ℂ)) (u v : D) :
    Integrable (fun x => f x * A.regular.form (m.move (a.eval x) u) (m.move (a.eval x) v)) := by
  exact (f.integrable.norm.mul_const (∑' p, A.majorant u v p)).mono'
    (f.continuous.mul ((A.regular_continuous m u v).comp a.cont)).aestronglyMeasurable
    (Eventually.of_forall fun x => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (A.regular_bound m u v _) (norm_nonneg _)))

variable {m A}

theorem weak (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : 𝓢(Y, ℂ)) (u v : D) :
    ⟪u,a.smear g pos A f v⟫_ℂ =
      ∫ x, f x * A.regular.form (m.move (a.eval x) u) (m.move (a.eval x) v) := by
  let Z := fun (p : ℕ × ℕ) (x : Y) =>
    f x * A.parts (m.move (a.eval x) u) (m.move (a.eval x) v) p
  let box := fun n => Finset.range n ×ˢ Finset.range n
  let S := fun (n : ℕ) (x : Y) => ∑ p ∈ box n, Z p x
  have bound (p : ℕ × ℕ) (x : Y) : ‖Z p x‖ ≤ ‖f x‖ * A.majorant u v p :=
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left
      (A.majorant_move m u v p (a.eval x)) (norm_nonneg _))
  have int (p : ℕ × ℕ) : Integrable (Z p) :=
    (f.integrable.norm.mul_const (A.majorant u v p)).mono'
      (f.continuous.mul ((A.parts_continuous m u v p).comp a.cont)).aestronglyMeasurable
      (Eventually.of_forall (bound p))
  have finite (n : ℕ) : ⟪s.trunc n u,a.smear g pos A f (s.trunc n v)⟫_ℂ =
      ∫ x, S n x := by
    unfold S box
    rw [integral_finset_sum _ (fun p _ => int p),Finset.sum_product]
    simp only [Sector.trunc,map_sum,sum_inner,inner_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [a.shell_form g pos A f (s.part_mem _ u) (s.part_mem _ v)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Z,Point.parts,m.part]
  have main := (s.trunc_limit u).inner (𝕜 := ℂ) (a.limit g pos A f v)
  refine tendsto_nhds_unique (main.congr finite) ?_
  refine tendsto_integral_of_dominated_convergence
    (fun x => ‖f x‖ * ∑' p, A.majorant u v p)
    (fun n => (integrable_finset_sum (box n) (fun p _ => int p)).aestronglyMeasurable)
    (f.integrable.norm.mul_const _) (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · apply (norm_sum_le _ _).trans
    refine (Finset.sum_le_sum fun p _ => bound p x).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((A.majorant_sum u v).sum_le_tsum (box n)
      (fun p _ => A.majorant_pos u v p)) (norm_nonneg _)
  · let r := m.move (a.eval x) u
    let z := m.move (a.eval x) v
    refine ((A.partial_limit r z).const_mul (f x)).congr fun n => ?_
    rw [A.rectangular,Finset.mul_sum]

end Chart


/-! ## From point data to the common family of closed fields

This constructor starts before any smearing operation. The only
locality condition it takes is a relation between bounded coordinates
of pairs of generating graphs. In particular it does not also request
a commutator identity for unbounded products on D.
-/

structure PointFamily (m : Motion s) (Λ : Type*) where
  grade : Grading s
  motion : ∀ x, Commute grade.Γ (m.U x)
  parity : Λ → Bool
  dual : Λ → Λ
  involutive : Function.Involutive dual
  parity_dual : ∀ a, parity (dual a) = parity a
  point : Λ → Point s
  conjugate : ∀ a u v, (point (dual a)).form u v = conj ((point a).form v u)
  graded : ∀ a (u v : D), (point a).form (grade.core u) v =
    sign (parity a) * (point a).form u (grade.core v)

namespace PointFamily
variable (F : PointFamily m Λ)

theorem grade_regular (a : Λ) (u v : D) :
    (F.point a).regular.form (F.grade.core u) v =
      sign (F.parity a) * (F.point a).regular.form u (F.grade.core v) := by
  refine tendsto_nhds_unique ((F.point a).partial_limit (F.grade.core u) v)
    ((((F.point a).partial_limit u (F.grade.core v)).const_mul (sign (F.parity a))).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h (w : D) : s.trunc n (F.grade.core w) = F.grade.core (s.trunc n w) := by
    rw [s.trunc_cut hn,s.trunc_cut hn]
    exact Subtype.ext (DFunLike.congr_fun (F.grade.energy n (Nat.cast_nonneg _)).symm.eq (w:H))
  rw [h,h,F.graded]

theorem move_grade (x : X) (v : D) :
    m.move x (F.grade.core v) = F.grade.core (m.move x v) :=
  Subtype.ext (DFunLike.congr_fun (F.motion x).symm.eq (v:H))

variable (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)

theorem grade_smear (a : Λ) (f : 𝓢(X, ℂ)) :
    let B := Chart.spacetime.smear g pos (F.point a) f
    F.grade.core * B = sign (F.parity a) • (B * F.grade.core) := by
  let B := Chart.spacetime.smear g pos (F.point a) f
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,F.grade.core (B v)⟫_ℂ = ⟪u,sign (F.parity a) • B (F.grade.core v)⟫_ℂ
  have e : ⟪u,F.grade.core (B v)⟫_ℂ = ⟪F.grade.core u,B v⟫_ℂ := by
    have h := ContinuousLinearMap.adjoint_inner_right F.grade.Γ (u : H) (B v : H)
    rw [F.grade.self] at h
    exact h
  rw [e,inner_smul_right]
  unfold B
  rw [Chart.weak,Chart.weak,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [F.move_grade,F.grade_regular,F.move_grade,mul_left_comm]

variable (t : Tests S)

def read (a : Λ) (f : t.compact) : Ops D :=
  Chart.spacetime.operator g pos (F.conjugate a) (t.schwartz f)

def Local : Prop :=
  ∀ (a b : Λ) (f h : t.compact), Apart (tsupport (t.val f)) (tsupport (t.val h)) →
    ∀ i j k l : Bool,
      (F.read g pos t a f).corner i j * (F.read g pos t b h).corner k l =
        sign (Fields.cornerParity (F.parity a) i j && Fields.cornerParity (F.parity b) k l) •
          ((F.read g pos t b h).corner k l * (F.read g pos t a f).corner i j)

def build (loc : F.Local g pos t) : Fields m t Λ where
  grade := F.grade
  parity := F.parity
  dual := F.dual
  involutive := F.involutive
  parity_dual := F.parity_dual
  point a := (F.point a).regular
  conjugate a := Point.regular_dual (F.conjugate a)
  smear a := ((Chart.spacetime.smear g pos (F.point a)).restrictScalars ℝ).comp t.schwartz
  integrable a f u v := Chart.spacetime.weak_integrable m (F.point a) (t.schwartz f) u v
  weak a f u v := Chart.spacetime.weak g pos (F.point a) (t.schwartz f) u v
  homogeneous a f := F.grade_smear g pos a (t.schwartz f)
  local_comm a b f h sep := (F.read g pos t a f).core_local (F.read g pos t b h) s.dense
    (F.parity a) (F.parity b) (loc a b f h sep)

theorem generator (loc : F.Local g pos t) (a : Λ) (f : t.compact) :
    (F.build g pos t loc).generator a f = F.read g pos t a f := by
  apply Subtype.ext
  rfl

theorem graphs (loc : F.Local g pos t) : (F.build g pos t loc).GraphLocal := by
  intro a b f h sep i j k l
  rw [F.generator,F.generator]
  exact loc a b f h sep i j k l

theorem original (loc : F.Local g pos t) (a : Λ) (d : ℝ) :
    ((F.build g pos t loc).point a).block d = (F.point a).block d :=
  (F.point a).regular_block d

end PointFamily

/-! ## Hilbert cyclicity suffices for all energy norms

We work in the direction U(-t e₀), so the infinitesimal action on
vectors is +iH. A vector orthogonal to all (1+H)-images of a dense
time-invariant family would have energy -1, which positivity excludes.
-/

namespace Motion
variable (m : Motion s)

def clock (t : ℝ) : Op := m.U (-(t • basis 0))

theorem clock_zero : m.clock 0 = 1 := by rw [clock,zero_smul,neg_zero,m.zero]

private theorem clock_add (t u : ℝ) : m.clock (t+u) = m.clock t * m.clock u := by
  rw [clock,clock,clock,add_smul,neg_add,m.add]

variable {m} (g : Generators m)
include g

private theorem part_deriv (j : ℕ) (v : D) (t : ℝ) :
    HasDerivAt (fun u => m.clock u (s.part j v))
      (Complex.I • m.clock t (s.part j (s.energy v))) t := by
  let project : (Op) →L[ℝ] H := (ContinuousLinearMap.apply ℂ H (v:H)).restrictScalars ℝ
  have h0 : HasDerivAt (fun u => m.clock u (s.part j v))
      (Complex.I • (s.part j (s.energy v) : H)) (t-t) := by
    have h := project.hasFDerivAt.comp_hasDerivAt 0 (m.band_deriv g j)
    have e : project ∘ m.band j = fun u => m.clock u (s.part j v) := by
      funext u
      change (m.band j u) v = _
      rw [band,m.panel_action]
      rfl
    rw [e] at h
    rw [sub_self]
    have f : (s.flow j * s.panel j) v = (s.part j (s.energy v) : H) := by
      rw [(s.panel_generator j le_rfl).1,ContinuousLinearMap.mul_apply,
        s.HP_apply (by positivity),show (s.energy (s.cut.core (by positivity : 0 ≤ (j:ℝ)+1) v):H) =
          s.P ((j:ℝ)+1) (s.energy v) from (s.cut.reduce _ (by positivity) v).symm]
      exact DFunLike.congr_fun (s.panel_high j le_rfl).2 (s.energy v : H)
    change HasDerivAt _ (Complex.I • ((s.flow j * s.panel j) (v : H))) _ at h
    rw [f] at h
    exact h
  have h := ((m.clock t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (h0.comp_sub_const t t)
  have step (u : ℝ) : m.clock t (m.clock (u-t) (s.part j v)) = m.clock u (s.part j v) := by
    rw [← ContinuousLinearMap.mul_apply,← m.clock_add,add_sub_cancel]
  simpa only [Function.comp_def,ContinuousLinearMap.coe_restrictScalars',
    map_smul,step] using h

theorem clock_deriv (v : D) (t : ℝ) :
    HasDerivAt (fun u => m.clock u v) (Complex.I • m.clock t (s.energy v)) t := by
  let f := fun (n : ℕ) (u : ℝ) => m.clock u (s.trunc n v)
  let q := fun (n : ℕ) (u : ℝ) => Complex.I • m.clock u (s.trunc n (s.energy v))
  have der (n : ℕ) (u : ℝ) : HasDerivAt (f n) (q n u) u := by
    have h := HasDerivAt.sum (u := Finset.range n) (fun j _ => part_deriv g j v u)
    simpa only [f,q,Sector.trunc,Submodule.coe_sum,map_sum,Finset.smul_sum] using h
  have unif : TendstoUniformly q (fun u => Complex.I • m.clock u (s.energy v)) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
    filter_upwards [(Metric.tendsto_nhds.mp (s.trunc_limit (s.energy v)) ε he)] with n hn
    intro u
    rw [dist_comm,dist_eq_norm] at hn
    rw [dist_eq_norm]
    unfold q
    rw [← smul_sub,← map_sub,norm_smul,Complex.norm_I,one_mul,clock,m.unit_norm]
    exact hn
  refine hasDerivAt_of_tendstoUniformly unif (Eventually.of_forall der) (fun u => ?_) t
  exact ((m.clock u).continuous.tendsto _).comp
    ((continuous_subtype_val.tendsto _).comp (s.trunc_limit v))

theorem clock_vacuum (t : ℝ) : m.clock t s.Ω = (s.Ω : H) := by
  have h (u : ℝ) : HasDerivAt (fun y => m.clock y s.Ω) 0 u := by
    simpa only [s.ground,Submodule.coe_zero,map_zero,smul_zero] using clock_deriv g s.Ω u
  have e := is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt)
    (fun u => (h u).deriv) t 0
  simpa only [m.clock_zero,ContinuousLinearMap.one_apply] using e

theorem energy_move (x : X) (v : D) :
    s.energy (m.move x v) = m.move x (s.energy v) := by
  have h := clock_deriv g (m.move x v) 0
  have k := ((m.U x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (clock_deriv g v 0)
  have e : (m.U x).restrictScalars ℝ ∘ (fun t => m.clock t v) =
      fun t => m.clock t (m.move x v) := by
    funext t
    change (m.U x * m.U (-(t • basis 0))) v = (m.U (-(t • basis 0)) * m.U x) v
    rw [← m.add,← m.add,add_comm]
  rw [e] at k
  have r := h.unique k
  rw [m.clock_zero,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.coe_restrictScalars',map_smul] at r
  exact Subtype.ext (smul_right_injective H Complex.I_ne_zero r)

end Motion


namespace Sector

variable (s : Sector D)

private theorem annihilator_zero (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re) (z : H)
    (hz : ∀ v : D, ⟪z,(((1 : EndD) + s.energy) v : H)⟫_ℂ = 0) : z = 0 := by
  refine tendsto_nhds_unique (s.exhaust z) (tendsto_const_nhds.congr fun n => ?_)
  let v := s.cut.core (Nat.cast_nonneg (α := ℝ) n) z
  have fix : s.P n v = (v:H) := s.cut.core_fixed (Nat.cast_nonneg _) z
  have fix' : s.P n (s.energy v) = (s.energy v : H) := by
    rw [s.cut.reduce _ (Nat.cast_nonneg n)]
    exact congrArg (fun u : D => (s.energy u : H)) (Subtype.ext fix)
  have h : ⟪v,v + s.energy v⟫_ℂ = 0 := by
    change ⟪s.P n z,(v : H) + (s.energy v : H)⟫_ℂ = 0
    rw [s.cut.hermitian _ (Nat.cast_nonneg n),map_add,fix,fix']
    exact hz v
  rw [inner_add_right] at h
  have e := congrArg Complex.re h
  have r : (⟪v,v⟫_ℂ).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [Complex.add_re,Complex.zero_re,r] at e
  have u : ‖v‖ = 0 := by nlinarith [pos v]
  exact (congrArg (fun y : D => (y : H)) (norm_eq_zero.mp u)).symm

end Sector

namespace Motion
variable {ι : Type*} (g : Generators m)
include g

private theorem phase_pair (z : H) (v : D) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp ((u:ℂ)*Complex.I) * ⟪z,m.clock u v⟫_ℂ)
      (Complex.exp ((t:ℂ)*Complex.I) * Complex.I *
        ⟪z,m.clock t (((1 : EndD) + s.energy) v)⟫_ℂ) t := by
  have a := (((hasDerivAt_id' t).ofReal_comp).mul_const Complex.I).cexp
  have b := (hasDerivAt_const t z).inner ℂ (clock_deriv g v t)
  have h := a.mul b
  simp only [Complex.ofReal_one,one_mul,inner_smul_right,inner_zero_left,add_zero] at h
  rw [LinearMap.add_apply,Module.End.one_apply,Submodule.coe_add,map_add,inner_add_right]
  convert h using 1
  ring

theorem dense_step (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re) (v : ι → D)
    (dense : Dense (Submodule.span ℂ (range fun i => (v i : H)) : Set H))
    (stable : ∀ i (t : ℝ), ∃ k, v k = m.move (-(t • basis 0)) (v i)) :
    Dense (Submodule.span ℂ (range fun i => (((1 : EndD) + s.energy) (v i) : H)) : Set H) := by
  let N := (1 : EndD) + s.energy
  let K := Submodule.span ℂ (range fun i => (N (v i) : H))
  change Dense (K : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro z hz
  have e (i : ι) (t : ℝ) : ⟪z,m.clock t (N (v i))⟫_ℂ = 0 := by
    obtain ⟨k,hk⟩ := stable i t
    have r : (N (v k) : H) = m.clock t (N (v i)) := by
      rw [hk]
      unfold N
      rw [LinearMap.add_apply,LinearMap.add_apply,Module.End.one_apply,Module.End.one_apply,
        energy_move g,Submodule.coe_add,Submodule.coe_add,map_add]
      rfl
    rw [← r]
    exact (K.mem_orthogonal' z).mp hz _ (Submodule.subset_span ⟨k,rfl⟩)
  have fixed (t : ℝ) : Complex.exp ((t:ℂ)*Complex.I) •
      ((innerSL ℂ z).comp (m.clock t)) = innerSL ℂ z := by
    apply ContinuousLinearMap.ext_on dense
    rintro _ ⟨i,rfl⟩
    have a (u : ℝ) : HasDerivAt
        (fun x : ℝ => Complex.exp ((x:ℂ)*Complex.I) * ⟪z,m.clock x (v i)⟫_ℂ) 0 u := by
      have b := phase_pair g z (v i) u
      rw [show ⟪z,m.clock u (((1:EndD)+s.energy) (v i))⟫_ℂ = 0 from e i u,mul_zero] at b
      exact b
    have h := is_const_of_deriv_eq_zero (fun u => (a u).differentiableAt) (fun u => (a u).deriv) t 0
    simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,m.clock_zero,
      ContinuousLinearMap.one_apply] using h
  apply s.annihilator_zero pos z
  intro u
  have h := phase_pair g z u 0
  have eq : (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I) * ⟪z,m.clock t u⟫_ℂ) =
      fun _ => ⟪z,(u : H)⟫_ℂ := funext fun t => DFunLike.congr_fun (fixed t) (u:H)
  rw [eq] at h
  have p := h.unique (hasDerivAt_const (0:ℝ) _)
  simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,m.clock_zero,
    ContinuousLinearMap.one_apply,mul_eq_zero,Complex.I_ne_zero,false_or] using p

end Motion


namespace Motion
variable {ι : Type*} (g : Generators m)
include g

/-- A dense time-invariant family of smooth vectors is a core for
every power. No spectral regularity of an individual word is assumed
beyond membership in the common domain. -/
theorem core_powers (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re) (v : ι → D)
    (dense : Dense (Submodule.span ℂ (range fun i => (v i : H)) : Set H))
    (stable : ∀ i (t : ℝ), ∃ k, v k = m.move (-(t • basis 0)) (v i))
    (n : ℕ) (x : D) (ε : ℝ) (he : 0 < ε) :
    ∃ w : D, (w : H) ∈ Submodule.span ℂ (range fun i => (v i : H)) ∧
      ‖(((1 : EndD) + s.energy)^n) (x-w)‖ < ε := by
  let N := (1 : EndD) + s.energy
  have commute (y : X) (u : D) : N (m.move y u) = m.move y (N u) := by
    unfold N
    rw [LinearMap.add_apply,LinearMap.add_apply,Module.End.one_apply,Module.End.one_apply,
      energy_move g]
    exact Subtype.ext (map_add (m.U y) (u:H) (s.energy u:H)).symm
  have shift (r : ℕ) (i : ι) (t : ℝ) :
      ∃ k, (N^r) (v k) = m.move (-(t • basis 0)) ((N^r) (v i)) := by
    induction r with
    | zero => simpa only [pow_zero,Module.End.one_apply] using stable i t
    | succ r ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨k,by rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,hk,commute]⟩
  have full (r : ℕ) : Dense (Submodule.span ℂ (range fun i => ((N^r) (v i) : H)) : Set H) := by
    induction r with
    | zero => simpa only [pow_zero,Module.End.one_apply] using dense
    | succ r ih =>
      rw [pow_succ']
      exact dense_step g pos (fun i => (N^r) (v i)) ih (shift r)
  let W := Submodule.span ℂ (range fun i => (v i : H))
  let Q := W.comap D.subtype
  let L := D.subtype.comp (N^n)
  have h : Submodule.span ℂ (range fun i => ((N^n) (v i) : H)) ≤ Q.map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨v i,show (v i : H) ∈ W from Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  obtain ⟨u,hu,hx⟩ := Metric.mem_closure_iff.mp (full n (L x)) ε he
  obtain ⟨w,hw,rfl⟩ := h hu
  rw [dist_eq_norm,← map_sub] at hx
  exact ⟨w,hw,hx⟩

end Motion

namespace Fields
variable (F : Fields m t Λ)

def HilbertCyclic : Prop := Dense (Submodule.span ℂ (range F.state) : Set H)

private theorem shift_word (g : Generators m) (w : List (Λ × t.compact)) (r : ℝ) :
    ∃ p : List (Λ × t.compact),
      (F.word p).act s.Ω = m.move (-(r • basis 0)) ((F.word w).act s.Ω) := by
  induction w with
  | nil =>
    refine ⟨[],?_⟩
    exact Subtype.ext (Motion.clock_vacuum g r).symm
  | cons a w ih =>
    obtain ⟨p,hp⟩ := ih
    let y := r • basis 0
    have hc : HasCompactSupport (fun x => t.val a.2 (x-y)) :=
      (show HasCompactSupport (t.val a.2) from a.2.property).comp_homeomorph (Homeomorph.subRight y)
    obtain ⟨f,hf⟩ := t.full _ ((t.smooth a.2).comp (contDiff_id.sub contDiff_const)) hc
    let k : t.compact := ⟨f,show HasCompactSupport (t.val f) from hf.symm ▸ hc⟩
    refine ⟨(a.1,k)::p,?_⟩
    rw [F.word_cons,F.word_cons]
    let v := (F.word w).act s.Ω
    change F.smear a.1 k ((F.word p).act s.Ω) = m.move (-y) (F.smear a.1 a.2 v)
    rw [hp]
    apply ext_inner_left ℂ
    intro u
    have e : ⟪u,m.move (-y) (F.smear a.1 a.2 v)⟫_ℂ =
        ⟪m.move y u,F.smear a.1 a.2 v⟫_ℂ := by
      change ⟪(u:H),m.U (-y) (F.smear a.1 a.2 v)⟫_ℂ = ⟪m.U y u,(F.smear a.1 a.2 v:H)⟫_ℂ
      rw [← m.unitary y,ContinuousLinearMap.adjoint_inner_right]
    rw [e,F.weak,F.weak,← integral_add_right_eq_self _ y]
    apply integral_congr_ae
    filter_upwards with z
    have l : m.move (z+y) u = m.move z (m.move y u) :=
      Subtype.ext (DFunLike.congr_fun (m.add z y) (u:H))
    have q : m.move (z+y) (m.move (-y) v) = m.move z v := by
      apply Subtype.ext
      change (m.U (z+y) * m.U (-y)) v = m.U z v
      rw [← m.add,add_neg_cancel_right]
    change (t.val f (z+y) : ℂ) * (F.point a.1).form (m.move (z+y) u)
      (m.move (z+y) (m.move (-y) v)) = _
    rw [hf,Function.comp_apply,id_eq,add_sub_cancel_right,l,q]

theorem energy_cyclic (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (h : F.HilbertCyclic) : F.EnergyCyclic :=
  Motion.core_powers g pos (fun w => (F.word w).act s.Ω) h (F.shift_word g)

end Fields


/-! ## Infinitesimal commutation and point supersymmetry variations -/

namespace Motion
variable (m : Motion s)

def onCore (x : X) : EndD :=
  ((m.U x).toLinearMap.comp D.subtype).codRestrict D (m.domain x)

def implementer (x : X) : Ops D :=
  ⟨m.onCore x,m.onCore (-x),by
    intro u v
    change ⟪m.U x u,(v:H)⟫_ℂ = ⟪(u:H),m.U (-x) v⟫_ℂ
    rw [← m.unitary x,ContinuousLinearMap.adjoint_inner_right]⟩

theorem conjugate_cut (x : X) (A : Ops D) {d : ℝ} (hd : 0 < d) :
    s.compress hd.le (m.implementer (-x) * A * m.implementer x) =
      (m.tr d).orbit (s.compress hd.le A) x := by
  ext v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,s.P d (m.U (-x) (A.act (m.move x (s.cut.core hd.le v))))⟫_ℂ =
    ⟪u,(m.tr d).L x (s.P d (A.act (s.cut.core hd.le ((m.tr d).R x v))))⟫_ℂ
  rw [← s.cut.hermitian d hd.le,← m.unitary x,ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_left ((m.tr d).L x),← s.cut.hermitian d hd.le,
    m.left d hd,show s.cut.core hd.le ((m.tr d).R x v) = m.move x (s.cut.core hd.le v) from
      Subtype.ext (m.right d hd x v)]

end Motion

namespace Generators
variable (g : Generators m)

/-- Equality of formal commutators is checked on the common core.
The implication to full translations uses only the bounded compressed
orbits and separation by all positive energy projections. -/
theorem intertwines (A : Ops D) (h : ∀ i, Commute (g.π i) A) (x : X) (v : D) :
    A.act (m.move x v) = m.move x (A.act v) := by
  have inv : m.implementer (-x) * A * m.implementer x = A := by
    apply s.ext
    intro d hd
    rw [m.conjugate_cut x A hd]
    let T := (m.tr d).orbit (s.compress hd.le A)
    have diff : Differentiable ℝ T := (m.tr d).differentiable _
    have eq (z : X) (i : I) : (fderiv ℝ T z) (basis i) = 0 := by
      have a := g.direction i (fun _ => s.compress hd.le A) hd z
      have he : g.π i * A - A * g.π i = (0:Ops D) := sub_eq_zero.mpr (h i).eq
      rw [g.partial_apply,← g.bracket hd,he,map_zero,smul_zero] at a
      have zero : (m.tr d).orbit 0 z = 0 := by rw [Translations.orbit,mul_zero,zero_mul]
      rw [zero] at a
      exact ((diff z).hasFDerivAt.hasLineDerivAt (basis i)).unique a
    have df (z : X) : fderiv ℝ T z = 0 := by
      ext w
      have dec : (∑ i, w i • basis i) = w := by
        ext j
        simp [basis,Pi.single_apply,Finset.sum_apply]
      rw [← dec,map_sum]
      simp only [map_smul,eq,smul_zero,Finset.sum_const_zero,ContinuousLinearMap.zero_apply]
    exact (is_const_of_fderiv_eq_zero diff df x 0).trans ((m.tr d).origin _)
  have e := congrArg (fun B : Ops D => m.move x (B.act v)) inv
  change m.move x (m.move (-x) (A.act (m.move x v))) = m.move x (A.act v) at e
  have cancel (u : D) : m.move x (m.move (-x) u) = u := by
    apply Subtype.ext
    change (m.U x * m.U (-x)) u = (u : H)
    rw [← m.add,add_neg_cancel,m.zero,ContinuousLinearMap.one_apply]
  rw [cancel] at e
  exact e

end Generators

namespace Charges
variable {g : Generators m} {e : Grading s} (q : Charges g e)

def realOp (z w : ℂ) : Ops D :=
  ⟨D3.realCharge q.physical z w,D3.realCharge q.physical z w,D3.charge_sym q.physical z w⟩

theorem real_motion (z w : ℂ) (x : X) (v : D) :
    D3.realCharge q.physical z w (m.move x v) = m.move x (D3.realCharge q.physical z w v) := by
  apply g.intertwines (q.realOp z w) _ x v
  intro i
  apply Subtype.ext
  change Commute (q.physical.P i) (D3.realCharge q.physical z w)
  unfold D3.realCharge
  exact ((q.physical.commQ i 0).smul_right z |>.add_right
    ((q.physical.commQ i 1).smul_right w)).add_right
      (((q.physical.commBar i 0).smul_right _).add_right
        ((q.physical.commBar i 1).smul_right _))

end Charges


namespace Fields
variable {g : Generators m} (F : Fields m t Λ) (q : Charges g F.grade)

/-- Closure of the list of point fields under a real supercharge.
The transformed label is chosen once, before any test or region. -/
def PointVariations : Prop :=
  ∀ (a : Λ) (z w : ℂ), ∃ b : Λ, ∀ u v : D,
    (F.point b).form u v =
      (F.point a).form (D3.realCharge q.physical z w u) v -
        sign (F.parity a) * (F.point a).form u (D3.realCharge q.physical z w v)

theorem variations (h : F.PointVariations q) (a : Λ) (z w : ℂ) :
    ∃ b : Λ, ∀ f : t.compact, F.smear b f =
      D3.realCharge q.physical z w * F.smear a f -
        sign (F.parity a) • (F.smear a f * D3.realCharge q.physical z w) := by
  obtain ⟨b,hb⟩ := h a z w
  refine ⟨b,fun f => ?_⟩
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,Module.End.mul_apply,
    inner_sub_right,inner_smul_right,← D3.charge_sym q.physical z w,
    F.weak,F.weak,F.weak,← integral_const_mul,← integral_sub (F.integrable _ _ _ _)
      ((F.integrable a f u _).const_mul (sign (F.parity a)))]
  apply integral_congr_ae
  filter_upwards with x
  rw [hb,q.real_motion,q.real_motion,mul_sub,mul_left_comm _ (sign _)]

/-- Instantiate O with any diamond for the bounded net. -/
theorem super_local (h : F.PointVariations q) (O : Set X) (a : Λ) (f : t.compact)
    (hf : tsupport (t.val f) ⊆ O) (z w : ℂ) :
    D3.realCharge q.physical z w * F.smear a f -
      sign (F.parity a) • (F.smear a f * D3.realCharge q.physical z w)
        ∈ Ops.act '' F.generators O := by
  obtain ⟨b,hb⟩ := F.variations q h a z w
  exact ⟨F.generator b f,⟨b,f,hf,rfl⟩,hb f⟩

end Fields

/-! ## Point divergence and compact stress conservation -/

namespace Generators
variable (g : Generators m)

theorem omega_core (i : I) {d : ℝ} (hd : 0 < d) (x : H) :
    s.cut.core hd.le (g.omega i d x) = (g.π i).act (s.cut.core hd.le x) := by
  rw [omega,dif_pos hd]
  apply Subtype.ext
  change s.P d ((g.π i).act (s.cut.core hd.le x)) = _
  rw [g.reduce d hd,show s.cut.core hd.le (s.cut.core hd.le x) = s.cut.core hd.le x
    from Subtype.ext (s.cut.core_fixed hd.le x)]

theorem omega_self (i : I) {d : ℝ} (hd : 0 < d) : adj (g.omega i d) = g.omega i d := by
  have h (v : H) : s.P d (g.omega i d v) = g.omega i d v := by
    have e := congrArg (fun u : D => (u:H)) (g.omega_core i hd v)
    rw [omega,dif_pos hd] at e ⊢
    exact e
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,← h y,s.cut.hermitian d hd.le,
    ← h x,← s.cut.hermitian d hd.le y,omega,dif_pos hd]
  exact ((g.π i).self_iff.mp (g.hermitian i)) (s.cut.core hd.le y) (s.cut.core hd.le x)

theorem partial_form (i : I) (A : Point s) {d : ℝ} (hd : 0 < d) (x y : H) :
    let u := s.cut.core hd.le x
    let v := s.cut.core hd.le y
    ⟪x,g.partialBlock i A.block d y⟫_ℂ =
      Complex.I * (A.form ((g.π i).act u) v - A.form u ((g.π i).act v)) := by
  rw [partial_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,inner_smul_right,inner_sub_right,
    ← ContinuousLinearMap.adjoint_inner_left (g.omega i d),g.omega_self i hd,
    A.matrix hd,A.matrix hd,g.omega_core i hd,g.omega_core i hd]

end Generators

namespace Currents
variable {F : Fields m hookTests Λ} (C : Currents F) (g : Generators m)

/-- The weak divergence at the origin, with both legs in D. The
Minkowski sign raises the derivative index. -/
def Divergence : Prop :=
  ∀ j (u v : D), (∑ i : I, (Hook.sg i : ℂ) *
    ((F.point (C.stress j i)).form ((g.π i).act u) v -
      (F.point (C.stress j i)).form u ((g.π i).act v))) = 0

theorem conserved (law : C.Divergence g) : Hook.Conserved C.T := by
  intro j f hf
  let W := fun (i : I) (d : ℝ) => Hook.sg i •
    (-g.partialBlock i (F.point (C.stress j i)).block d)
  have rep (i : I) : Represents m hookTests (fun v => C.T j i (Hook.U i v)) (W i) := by
    have e (v : Hook.S) : C.T j i (Hook.U i v) = Hook.sg i • C.T j i (Hook.D i v) :=
      map_smul (C.T j i) _ _
    simp_rw [e]
    exact ((F.represents (C.realT j i)).preDeriv g i).smul (Hook.sg i)
  apply s.ext
  intro d hd
  have zero : (∑ i, W i d) = 0 := by
    ext y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.sum_apply,inner_sum,ContinuousLinearMap.zero_apply,inner_zero_right]
    refine Eq.trans ?_ (show -Complex.I * 0 = 0 from mul_zero _)
    rw [← law j (s.cut.core hd.le x) (s.cut.core hd.le y),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold W
    rw [ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply,← Complex.coe_smul,inner_smul_right,inner_neg_right,
      g.partial_form i _ hd]
    ring
  have h := (Represents.sum rep).test d hd f hf
  rw [zero] at h
  simpa only [Translations.orbit,mul_zero,zero_mul,smul_zero,integral_zero,map_zero] using h

end Currents

/-! ## Kernel dependency audit -/

#print axioms XuGap.Continuum.Sector.dense
#print axioms XuGap.Continuum.Hamiltonian.level_iff
#print axioms XuGap.Continuum.Hamiltonian.smooth_iff
#print axioms XuGap.Continuum.Hamiltonian.in_domain
#print axioms XuGap.Continuum.Hamiltonian.stable
#print axioms XuGap.Continuum.Hamiltonian.action
#print axioms XuGap.Continuum.Hamiltonian.ground_mem
#print axioms XuGap.Continuum.Hamiltonian.ground_zero
#print axioms XuGap.Continuum.Sector.common
#print axioms XuGap.Continuum.Sector.symmetry
#print axioms XuGap.Continuum.Sector.nest
#print axioms XuGap.Continuum.Sector.fix
#print axioms XuGap.Continuum.Sector.projection
#print axioms XuGap.Continuum.Ops.pair
#print axioms XuGap.Continuum.Ops.involution
#print axioms XuGap.Continuum.Ops.reverse
#print axioms XuGap.Continuum.Ops.graph
#print axioms XuGap.Continuum.Ops.graph_pair
#print axioms XuGap.Continuum.Ops.closable
#print axioms XuGap.Continuum.Ops.closed
#print axioms XuGap.Continuum.Sector.product
#print axioms XuGap.Continuum.Sector.HP_apply
#print axioms XuGap.Continuum.Sector.vac
#print axioms XuGap.Continuum.Sector.ham
#print axioms XuGap.Continuum.Sector.unique_low
#print axioms XuGap.Continuum.Point.onBand_bound
#print axioms XuGap.Continuum.Point.matrix
#print axioms XuGap.Continuum.Point.bound
#print axioms XuGap.Continuum.Point.restrict
#print axioms XuGap.Continuum.Point.growth
#print axioms XuGap.Continuum.Point.adjoint_block
#print axioms XuGap.Continuum.Tests.deriv_mem
#print axioms XuGap.Continuum.Fields.paired
#print axioms XuGap.Continuum.Fields.read_eq
#print axioms XuGap.Continuum.Fields.generator_star
#print axioms XuGap.Continuum.Fields.dual_read
#print axioms XuGap.Continuum.Fields.close_pair
#print axioms XuGap.Continuum.Fields.word_cons
#print axioms XuGap.Continuum.Fields.word_star
#print axioms XuGap.Continuum.Fields.cyclic
#print axioms XuGap.Continuum.Fields.right_state
#print axioms XuGap.Continuum.Fields.cyclic_right
#print axioms XuGap.Continuum.Ops.self_iff
#print axioms XuGap.Continuum.Fields.test
#print axioms XuGap.Continuum.Fields.represents
#print axioms XuGap.Continuum.Represents.post
#print axioms XuGap.Continuum.Represents.physical
#print axioms XuGap.Continuum.Represents.add
#print axioms XuGap.Continuum.Represents.smul
#print axioms XuGap.Continuum.Represents.neg
#print axioms XuGap.Continuum.Represents.sub
#print axioms XuGap.Continuum.Represents.sum
#print axioms XuGap.Continuum.Generators.partial_apply
#print axioms XuGap.Continuum.Generators.direction
#print axioms XuGap.Continuum.Generators.bracket
#print axioms XuGap.Continuum.Represents.preDeriv
#print axioms XuGap.Continuum.Packet.compact
#print axioms XuGap.Continuum.Packet.evaluates
#print axioms XuGap.Continuum.Packet.valid
#print axioms XuGap.Continuum.Packet.integrate
#print axioms XuGap.Continuum.Represents.inserts
#print axioms XuGap.Continuum.Represents.point_limit
#print axioms XuGap.Continuum.Represents.restrict
#print axioms XuGap.Continuum.Generators.scaled
#print axioms XuGap.Continuum.Generators.timeLaw
#print axioms XuGap.Continuum.Generators.orbit_diff
#print axioms XuGap.Continuum.Represents.infinitesimal
#print axioms XuGap.Continuum.Growth.add
#print axioms XuGap.Continuum.Growth.smul
#print axioms XuGap.Continuum.Growth.neg
#print axioms XuGap.Continuum.Growth.sub
#print axioms XuGap.Continuum.Growth.sum
#print axioms XuGap.Continuum.Growth.diff
#print axioms XuGap.Continuum.Growth.uniform
#print axioms XuGap.Continuum.Currents.project
#print axioms XuGap.Continuum.RealComponent.of_label
#print axioms XuGap.Continuum.RealComponent.neg
#print axioms XuGap.Continuum.RealComponent.smul
#print axioms XuGap.Continuum.RealComponent.sub
#print axioms XuGap.Continuum.RealComponent.sum
#print axioms XuGap.Continuum.RealComponent.preD
#print axioms XuGap.Continuum.Currents.component
#print axioms XuGap.Continuum.Currents.represents
#print axioms XuGap.Continuum.Currents.unique
#print axioms XuGap.Continuum.Currents.polynomial
#print axioms XuGap.Continuum.Currents.derivative
#print axioms XuGap.Continuum.Currents.smears
#print axioms XuGap.Continuum.Currents.inserts
#print axioms XuGap.Continuum.Currents.translates
#print axioms XuGap.Continuum.Fields.read_mem
#print axioms XuGap.Continuum.Fields.commute
#print axioms XuGap.Continuum.Fields.even_commute
#print axioms XuGap.Continuum.Fields.word_local
#print axioms XuGap.Continuum.Sector.scalar
#print axioms XuGap.Continuum.Sector.detect
#print axioms XuGap.Continuum.Sector.ext
#print axioms XuGap.Continuum.Fields.translates
#print axioms XuGap.Continuum.Packet.shrinking
#print axioms XuGap.Continuum.Supported.smul
#print axioms XuGap.Continuum.Supported.derivative
#print axioms XuGap.Continuum.Currents.component_local
#print axioms XuGap.Continuum.Currents.obs_local
#print axioms XuGap.Continuum.Currents.local_read
#print axioms XuGap.Continuum.Currents.ordinary
#print axioms XuGap.Continuum.Currents.word_ordinary
#print axioms XuGap.Continuum.Currents.obs_ordinary
#print axioms XuGap.Continuum.Currents.toWord
#print axioms XuGap.Continuum.Currents.compose_smears
#print axioms XuGap.Continuum.Currents.compose_inserts
#print axioms XuGap.Continuum.Currents.compose_diff
#print axioms XuGap.Continuum.Currents.energy
#print axioms XuGap.Continuum.Currents.time
#print axioms XuGap.Continuum.Currents.ward_family
#print axioms XuGap.Continuum.Currents.gap_of_shells
#print axioms XuGap.Continuum.Ops.closedGraph_eq
#print axioms XuGap.Continuum.Ops.preserves_of_core
#print axioms XuGap.Continuum.Grading.twist_self
#print axioms XuGap.Continuum.Fields.graded_graph
#print axioms XuGap.Continuum.Fields.mem_bounded
#print axioms XuGap.Continuum.Fields.mem_observations
#print axioms XuGap.Continuum.Fields.reducers_adjoint
#print axioms XuGap.Continuum.Fields.bounded_adjoint
#print axioms XuGap.Continuum.Fields.observations_adjoint
#print axioms XuGap.Continuum.Fields.isotony
#print axioms XuGap.Continuum.Fields.observations_mono
#print axioms XuGap.Continuum.Fields.strong_closed
#print axioms XuGap.Continuum.Ops.corner_adjoint
#print axioms XuGap.Continuum.Ops.move_corner
#print axioms XuGap.Continuum.Ops.reduces_iff
#print axioms XuGap.Continuum.Fields.corner_local
#print axioms XuGap.Continuum.Fields.affiliated
#print axioms XuGap.Continuum.Fields.grade_corner
#print axioms XuGap.Continuum.Fields.strong_local
#print axioms XuGap.Continuum.Fields.commutant
#print axioms XuGap.Continuum.Ops.on_graph
#print axioms XuGap.Continuum.Ops.dual_on_graph
#print axioms XuGap.Continuum.Fields.regularize
#print axioms XuGap.Continuum.Fields.invariant_of_bounded
#print axioms XuGap.Continuum.Fields.cyclic_fields
#print axioms XuGap.Continuum.Fields.cyclic_bounded
#print axioms XuGap.Continuum.Grading.hermitian
#print axioms XuGap.Continuum.Charges.bar_odd
#print axioms XuGap.Continuum.Charges.bar_comm
#print axioms XuGap.Continuum.Charges.time
#print axioms XuGap.Continuum.Charges.cut
#print axioms XuGap.Continuum.Charges.vacuum
#print axioms XuGap.Continuum.Charges.positive
#print axioms XuGap.Continuum.Charges.bound
#print axioms XuGap.Continuum.Charges.adjoint
#print axioms XuGap.Continuum.Sector.reverse_nest
#print axioms XuGap.Continuum.Sector.panel_high
#print axioms XuGap.Continuum.Sector.panel_low
#print axioms XuGap.Continuum.Sector.panel_idem
#print axioms XuGap.Continuum.Sector.panel_self
#print axioms XuGap.Continuum.Sector.panel_contract
#print axioms XuGap.Continuum.Sector.panel_core
#print axioms XuGap.Continuum.Sector.panels_sum
#print axioms XuGap.Continuum.Sector.panels_limit
#print axioms XuGap.Continuum.Sector.rapid
#print axioms XuGap.Continuum.Sector.pieces_read
#print axioms XuGap.Continuum.Sector.in_shell
#print axioms XuGap.Continuum.Sector.shell_energy
#print axioms XuGap.Continuum.Sector.shell_bounds
#print axioms XuGap.Continuum.Sector.center_form
#print axioms XuGap.Continuum.Sector.center_squared
#print axioms XuGap.Continuum.Sector.shell_lower
#print axioms XuGap.Continuum.Sector.unit_interval
#print axioms XuGap.Continuum.Sector.panel_reduce
#print axioms XuGap.Continuum.Sector.panel_generator
#print axioms XuGap.Continuum.Sector.left_apply
#print axioms XuGap.Continuum.Sector.disjoint
#print axioms XuGap.Continuum.Sector.assemble
#print axioms XuGap.Continuum.Chart.cap_pos
#print axioms XuGap.Continuum.Chart.cost_nonneg
#print axioms XuGap.Continuum.Chart.continuous
#print axioms XuGap.Continuum.Chart.point
#print axioms XuGap.Continuum.Chart.derivative
#print axioms XuGap.Continuum.Chart.integrable
#print axioms XuGap.Continuum.Chart.projected
#print axioms XuGap.Continuum.Chart.existence
#print axioms XuGap.Continuum.Chart.resolves
#print axioms XuGap.Continuum.Chart.identifies
#print axioms XuGap.Continuum.Chart.energy
#print axioms XuGap.Continuum.Chart.on_shell
#print axioms XuGap.Continuum.Chart.orbit
#print axioms XuGap.Continuum.Chart.shell_orbit
#print axioms XuGap.Continuum.Chart.shell_form
#print axioms XuGap.Continuum.Sector.part_mem
#print axioms XuGap.Continuum.Sector.trunc_limit
#print axioms XuGap.Continuum.Sector.summation_bound
#print axioms XuGap.Continuum.Sector.trunc_bound
#print axioms XuGap.Continuum.Sector.trunc_energy
#print axioms XuGap.Continuum.Sector.time_limit
#print axioms XuGap.Continuum.Chart.conjugate_value
#print axioms XuGap.Continuum.Chart.limit
#print axioms XuGap.Continuum.Chart.pair
#print axioms XuGap.Continuum.Chart.cut_form
#print axioms XuGap.Continuum.Temporal.cap_pos
#print axioms XuGap.Continuum.Temporal.pair
#print axioms XuGap.Continuum.Temporal.cut_form
#print axioms XuGap.Continuum.Chart.compressed
#print axioms XuGap.Continuum.Fields.compact_eq
#print axioms XuGap.Continuum.Fields.compact_energy
#print axioms XuGap.Continuum.Fields.time_star
#print axioms XuGap.Continuum.Fields.time_test
#print axioms XuGap.Continuum.Fields.graded_word
#print axioms XuGap.Continuum.Fields.graded_local
#print axioms XuGap.Continuum.Fields.point_recovery
#print axioms XuGap.Continuum.Fields.grade_block
#print axioms XuGap.Continuum.Bernstein.step_contract
#print axioms XuGap.Continuum.Bernstein.step_deriv
#print axioms XuGap.Continuum.Bernstein.expansion
#print axioms XuGap.Continuum.Bernstein.convergence
#print axioms XuGap.Continuum.Sector.flow_self
#print axioms XuGap.Continuum.Motion.panel_action
#print axioms XuGap.Continuum.Motion.band_zero
#print axioms XuGap.Continuum.Motion.band_add
#print axioms XuGap.Continuum.Motion.band_at
#print axioms XuGap.Continuum.Motion.band_contract
#print axioms XuGap.Continuum.Motion.band_deriv
#print axioms XuGap.Continuum.Chart.ambient
#print axioms XuGap.Continuum.Chart.transport
#print axioms XuGap.Continuum.Temporal.transport
#print axioms XuGap.Continuum.Temporal.spectral
#print axioms XuGap.Continuum.Temporal.atPoint_spectral
#print axioms XuGap.Continuum.Ops.adjoint_closed
#print axioms XuGap.Continuum.Ops.adjoint_dense
#print axioms XuGap.Continuum.Ops.closure_adjoint
#print axioms XuGap.Continuum.Ops.double_adjoint
#print axioms XuGap.Continuum.Ops.corner_fixed
#print axioms XuGap.Continuum.Ops.core_local
#print axioms XuGap.Continuum.Sector.trunc_cut
#print axioms XuGap.Continuum.Sector.trunc_fixed
#print axioms XuGap.Continuum.Sector.weight_pos
#print axioms XuGap.Continuum.Sector.weight_sum
#print axioms XuGap.Continuum.Point.majorant_sum
#print axioms XuGap.Continuum.Point.majorant_pos
#print axioms XuGap.Continuum.Point.parts_le
#print axioms XuGap.Continuum.Point.parts_sum
#print axioms XuGap.Continuum.Point.rectangular
#print axioms XuGap.Continuum.Point.partial_limit
#print axioms XuGap.Continuum.Point.regular_fixed
#print axioms XuGap.Continuum.Point.regular_block
#print axioms XuGap.Continuum.Point.regular_dual
#print axioms XuGap.Continuum.Motion.unit_norm
#print axioms XuGap.Continuum.Motion.part
#print axioms XuGap.Continuum.Point.majorant_move
#print axioms XuGap.Continuum.Point.parts_continuous
#print axioms XuGap.Continuum.Point.regular_continuous
#print axioms XuGap.Continuum.Point.regular_bound
#print axioms XuGap.Continuum.Chart.weak_integrable
#print axioms XuGap.Continuum.Chart.weak
#print axioms XuGap.Continuum.PointFamily.grade_regular
#print axioms XuGap.Continuum.PointFamily.move_grade
#print axioms XuGap.Continuum.PointFamily.grade_smear
#print axioms XuGap.Continuum.PointFamily.generator
#print axioms XuGap.Continuum.PointFamily.graphs
#print axioms XuGap.Continuum.PointFamily.original
#print axioms XuGap.Continuum.Motion.clock_zero
#print axioms XuGap.Continuum.Motion.clock_deriv
#print axioms XuGap.Continuum.Motion.clock_vacuum
#print axioms XuGap.Continuum.Motion.energy_move
#print axioms XuGap.Continuum.Motion.dense_step
#print axioms XuGap.Continuum.Motion.core_powers
#print axioms XuGap.Continuum.Fields.energy_cyclic
#print axioms XuGap.Continuum.Motion.conjugate_cut
#print axioms XuGap.Continuum.Generators.intertwines
#print axioms XuGap.Continuum.Charges.real_motion
#print axioms XuGap.Continuum.Fields.variations
#print axioms XuGap.Continuum.Fields.super_local
#print axioms XuGap.Continuum.Generators.omega_core
#print axioms XuGap.Continuum.Generators.omega_self
#print axioms XuGap.Continuum.Generators.partial_form
#print axioms XuGap.Continuum.Currents.conserved

end XuGap.Continuum
