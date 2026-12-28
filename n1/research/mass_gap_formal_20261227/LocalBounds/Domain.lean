import LocalBounds.Joint
import LocalBounds.Continuum

/-!
# From a family on the common domain to Appendix E

Use actual finite words, generator commutators and one real test
space. The bounded columns come from the closed graph construction.
Restricting all cuts to one domain fixes the inserted and vacuum
operators, including their adjoint order.
-/
noncomputable section
open Filter Topology MeasureTheory Asymptotics Set
open scoped InnerProductSpace ContDiff ENat
namespace XuGap
open Hook Compose
open Continuum (Sector Ops Point Motion Generators Represents Fields Packet)

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4000

open Continuum (hookTests)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : Submodule ℂ H} {s : Sector U} {m : Motion s}

def Compose.regularize (Z : Index → Read (Ops U)) (a : Packet) (i : Index) (n : ℕ) :=
  Z i (a.probe hookTests n)

private def columnMap (s : Sector U) {d : ℝ} (hd : 0 < d) : Ops U →ₗ[ℝ] Op H where
  toFun := s.right hd.le
  map_add' A B := by ext x; rfl
  map_smul' c A := by ext x; rfl

variable {T : I → I → Read (Ops U)} {J : I → Read (Ops U)} {c : ℝ}
  {Z : Index → Read (Ops U)} {D : Index → ℝ → Op H} {grad : I × Index → ℝ → Op H}

/-- Test-level equality fixes the tensor projection, its sign and its
transpose once, independently of the energy and the hook family. -/
theorem Compose.smear_of_components
    (rep : ∀ i, Represents m hookTests (Z i) (D i))
    (project : ∀ f, Compact f → field T J c f =
      ∑ i : Fin N, Z (index i) (component f i)) :
    smears m.tr s.P D s.external T J c := by
  intro d hd b hdb Q hq f hf
  have h (i : Fin N) := (rep (index i)).physical hd hdb Q hq
    (f := component f i) (hf _ _ _)
  rw [project f hf]
  constructor
  · change _ = Q * columnMap s hd _
    rw [map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (h i).1
  · change _ = Q * columnMap s hd ((Continuum.Ops.starRead (D := U)) _)
    rw [map_sum,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (h i).2

theorem Compose.insert_of_components
    (rep : ∀ i, Represents m hookTests (Z i) (D i)) (a : Packet) :
    inserts m.tr s.P D s.external a.p (regularize Z a) := by
  intro d hd b hdb Q hq i n
  exact (rep i).inserts a hd hdb Q hq n

theorem Compose.restrict_of_components
    (rep : ∀ i, Represents m hookTests (Z i) (D i)) (a : Packet) :
    ∀ i d b, 0 < d → d ≤ b → D i d = (s.P d).comp ((D i b).comp (s.P d)) :=
  fun i _ _ hd hdb => (rep i).restrict a hd hdb

theorem Compose.ground_generators (g : Generators m) :
    (∀ b, 0 < b → HasLineDerivAt ℝ (m.tr b).L (Complex.I • s.HP b) 0 (e 0)) ∧
    (∀ b, 0 < b → HasLineDerivAt ℝ (m.tr b).R (-Complex.I • s.HP b) 0 (e 0)) := by
  constructor
  · intro b hb
    simpa only [g.time,Continuum.Sector.HP,dif_pos hb.le] using g.left b hb 0
  · intro b hb
    simpa only [g.time,Continuum.Sector.HP,dif_pos hb.le] using g.right b hb 0

theorem Compose.derivative_of_components
    (rep : ∀ i, Represents m hookTests (Z i) (D i)) (g : Generators m) (a : Packet)
    (deriv : ∀ d, 0 < d → ∀ μ i, HasLineDerivAt ℝ ((m.tr d).orbit (D i d))
      (grad (μ,i) d) 0 (e μ)) :
    infinitesimal m.tr grad s.external g.π a.p (regularize Z a) := by
  intro d hd μ i
  refine Eventually.of_forall fun n => ?_
  have h := g.direction μ (D i) hd 0
  rw [(m.tr d).origin] at h
  have eq : grad (μ,i) d = g.partialBlock μ (D i) d := (deriv d hd μ i).unique h
  rw [eq]
  exact (rep i).infinitesimal g a hd μ n

/-- The derivative premise above is the point derivative of the
generated FZ field on this same band. No stress identity is used. -/
theorem Compose.fz_derivative
    {A : Superalgebra U} {V τ : Type*} [AddCommGroup V] [Module ℂ V]
    (M : PointMultiplet A V τ) {P : ℝ → Op H} (r : EnergyCut (A.P 0) P)
    {tr : ℝ → Translations H} {read : ℝ → V →ₗ[ℂ] Op H}
    (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M r ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (F t ht).trans = tr t ∧ (F t ht).read = read t)
    (T : D1.Vec → D1.Vec → V) (o : Bool) (κ : ℝ) :
    ∀ d, 0 < d → ∀ μ i, HasLineDerivAt ℝ
      ((tr d).orbit (D1.values M T read o κ i d))
      (D1.gradients M T read o κ (μ,i) d) 0 (e μ) := by
  intro d hd μ i
  have hv : e μ = D1.axis μ := by
    funext j
    simp [e,D1.axis,Pi.single_apply,eq_comm]
  rw [D1.values,D1.gradients,D1.partial_apply,hv,← (same d hd).1,← (same d hd).2]
  exact (F d hd).derivative μ _

#print axioms XuGap.Compose.derivative_of_components
#print axioms XuGap.Compose.fz_derivative

#print axioms XuGap.Compose.smear_of_components
#print axioms XuGap.Compose.insert_of_components
#print axioms XuGap.Compose.restrict_of_components
#print axioms XuGap.Compose.ground_generators
end XuGap
end

/-! The origins of the two rectangular translation laws in D.1.
The column P R = U P on a single band determines the restrictions
to all smaller bands. There is no hypothesis on the extension of
the group outside its physical band. -/
noncomputable section
open scoped InnerProductSpace
namespace XuGap
open Hook

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 135000

local notation "adj" => ContinuousLinearMap.adjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {G : Module.End ℂ D} {P : ℝ → Op H}
  {U : X → Op H} {tr : ℝ → Translations H}

private theorem cutAdjoint (r : EnergyCut G P) {e : ℝ} (he : 0 < e) : adj (P e) = P e := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,r.hermitian e he.le]

omit [CompleteSpace H] in
private theorem no_excess (r : EnergyCut G P) {e : ℝ} (he : 0 < e) (x : H)
    (bound : ‖x‖ ≤ ‖P e x‖) : x = P e x := by
  have h : ⟪x,P e x⟫_ℂ = ⟪P e x,P e x⟫_ℂ := by
    rw [r.hermitian e he.le x (P e x),r.idem e he.le]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have a := norm_sub_sq (𝕜 := ℂ) x (P e x)
  rw [h,inner_self_eq_norm_sq] at a
  nlinarith [norm_nonneg x,norm_nonneg (P e x),norm_nonneg (x - P e x)]

private theorem ambient_norm (unitary : ∀ x, adj (U x) = U (-x))
    (zero : U 0 = 1) (add : ∀ x y, U (x+y) = U x * U y) (x : X) (v : H) :
    ‖U x v‖ = ‖v‖ := by
  have h : ⟪U x v,U x v⟫_ℂ = ⟪v,v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,unitary,← ContinuousLinearMap.mul_apply,
      ← add,neg_add_cancel,zero,ContinuousLinearMap.one_apply]
  have q := congrArg (fun z : ℂ => RCLike.re z) h
  simp only [inner_self_eq_norm_sq] at q
  nlinarith [norm_nonneg (U x v),norm_nonneg v]

private theorem right_entry (r : EnergyCut G P)
    (unitary : ∀ x, adj (U x) = U (-x))
    (zero : U 0 = 1) (add : ∀ x y, U (x+y) = U x * U y)
    (right : ∀ b, 0 < b → ∀ x v, P b ((tr b).R x v) = U x (P b v))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : X) :
    (tr b).R x * P a = U x * P a := by
  ext v
  have hb := ha.trans_le hab
  have h : P b (P a v) = P a v :=
    r.of_powers hb.le (ψ := r.core ha.le v) ‖r.core ha.le v‖ fun n =>
      (r.low_powers ha.le (r.core_fixed ha.le v) n).2.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hab _) (norm_nonneg _))
  have eq := right b hb x (P a v)
  rw [h] at eq
  refine (no_excess r hb _ ?_).trans eq
  rw [ContinuousLinearMap.mul_apply,eq,ambient_norm unitary zero add]
  exact (((tr b).R x).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    ((tr b).normR x) (norm_nonneg _)).trans (one_mul _).le)

theorem Compose.reduced (r : EnergyCut G P)
    (unitary : ∀ x, adj (U x) = U (-x))
    (zero : U 0 = 1) (add : ∀ x y, U (x+y) = U x * U y)
    (right : ∀ b, 0 < b → ∀ x v, P b ((tr b).R x v) = U x (P b v))
    (dual : ∀ b, 0 < b → ∀ x, adj ((tr b).L x) = (tr b).R x)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : X) :
    P a * (tr b).L x = (tr a).L x * P a ∧
    (tr b).R x * P a = P a * (tr a).R x := by
  have h : (tr b).R x * P a = P a * (tr a).R x :=
    (right_entry r unitary zero add right ha hab x).trans
      (ContinuousLinearMap.ext (right a ha x)).symm
  refine ⟨?_,h⟩
  apply ContinuousLinearMap.adjoint.injective
  change adj ((P a).comp ((tr b).L x)) = adj (((tr a).L x).comp (P a))
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    cutAdjoint r ha,dual _ ha,dual _ (ha.trans_le hab)]
  exact h

#print axioms XuGap.Compose.reduced
end XuGap
end

/-! ## Identifying the field at every positive energy by uniqueness of limits -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
open Hook Compose
open Continuum (Sector Ops Motion Generators Represents Fields Packet Currents hookTests Growth)

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4500

variable {H V τ Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ H} {A : Superalgebra U}
  {s : Sector U} {m : Motion s} {B : Fields m hookTests Λ}
  {M : PointMultiplet A V τ} {r : EnergyCut (A.P 0) s.P}

/-- Only one family of regularizations has to match. This comparison
is entirely on the common domain, before cutting off any vector. -/
theorem Compose.match_band {d : ℝ} {hd : 0 < d}
    (F : D1.RealSmears M r hd.le) (v : V)
    {X : S → Ops U} {W : ℝ → Op H} (rep : Represents m hookTests X W)
    (a : Packet)
    (matchTest : ∀ n, D1.tested M (F.test n) v = (X (a.probe hookTests n)).act) :
    F.read v = W d := by
  have h := F.moll.point (F.trans.differentiable (F.read v)).continuous (F.trans.bound (F.read v))
  rw [F.trans.origin] at h
  refine tendsto_nhds_unique (h.congr' (Eventually.of_forall fun n => ?_)) (rep.point_limit a hd)
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [F.form,matchTest]
  change ⟪s.P d x,((X (a.probe hookTests n)).act (s.cut.core hd.le y) : H)⟫_ℂ = _
  rw [s.cut.hermitian d hd.le]
  rfl

def Compose.polarization (M : PointMultiplet A V τ) (χ : V) (o : Bool) (κ : ℝ) (i : Index) :=
  D1.cart3 (D1.project (D1.raw M o κ (D1.fzTensor M κ χ))) i.1 i.2.1 i.2.2

/-- Derive the compressed operators from the same two unprojected
current families. There are no prescribed polynomial coefficients,
projected operator identities on cuts or extra field labels. -/
theorem Compose.identified (C : Currents B) (g : Generators m) (a : Packet)
    (χ : V) (o : Bool) (κ : ℝ)
    (read : ℝ → V →ₗ[ℂ] Op H)
    (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M r ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (F t ht).read = read t)
    (physical : ∀ t, ∀ ht : 0 < t, ∀ n i,
      D1.tested M ((F t ht).test n) (polarization M χ o κ i) =
        (C.Z (D1.sign o * D1.coeff o κ) i (a.probe hookTests n)).act) :
    let D := D1.values M (D1.fzTensor M κ χ) read o κ
    (∀ i, Represents m hookTests (C.Z (D1.sign o * D1.coeff o κ) i) (D i)) ∧
      ∃ (p : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ i t, 0 < t → ‖D i t‖ ≤ c * (1+t)^p := by
  intro D
  have both (i : Index) : Represents m hookTests (C.Z (D1.sign o * D1.coeff o κ) i) (D i) ∧ Growth (D i) := by
    obtain ⟨W,rep,n,b,hb,hW⟩ := C.component g (D1.sign o * D1.coeff o κ) i
    have value (t : ℝ) (ht : 0 < t) : D i t = W t := by
      change read t (polarization M χ o κ i) = W t
      rw [← same t ht]
      exact match_band (hd := ht) (F t ht) _ rep a (fun n => physical _ ht n i)
    refine ⟨⟨rep.symmetric,?_⟩,n,b,hb,?_⟩
    · intro t ht f hf
      rw [value t ht,rep.test t ht f hf]
    · intro t ht
      rw [value t ht]
      exact hW t ht
  exact ⟨fun i => (both i).1,Continuum.Growth.uniform (fun i => (both i).2)⟩

#print axioms XuGap.Compose.match_band
#print axioms XuGap.Compose.identified
end XuGap
