import XuGap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Xu §§6–7 and D.1, projection and annular estimate

Source SYM_mass_gap_reviewed.tex (arXiv 2612.20720v2), lines 1044–1069,
1077–1088, 1108–1117, 1893–1919. Use the bispinor basis of XuGap.Superalgebra.
The overall factor suppressed in D.1 is restored when using the odd estimate.

* physical_projection identifies the polarized physical variation.
* projection_and_shell uses the symmetric FZ identification for a supplied T.
* constructed_band builds that identification from the two orders of variation.
* uniform_bands supplies the shells premise of gap_of_tensor_shells.
* low_transfer sums smaller shells starting at any positive t ≤ E.

OddEstimate concerns only the normalized, unvaried odd curl. The existence
of compatible continuum data and the separate strict vacuum step are open.
-/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace XuGap.D1

abbrev S := Fin 2
abbrev Vec := S × S
abbrev Z := ℂ × ℂ
abbrev Three (V : Type*) := Vec → Vec → Vec → V
abbrev Cubic (V : Type*) := S → S → S → V

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def eps (a b : S) : ℂ := if a = b then 0 else if a = 0 then 1 else -1

/-- The metric in spin coordinates, up to the cancelling common scale. -/
def g (u v : Vec) : ℂ := eps u.1 v.1 * eps u.2 v.2

def skew (X : Three V) (u v w : Vec) : V := (1/2 : ℂ) • (X u v w - X v u w)

def tr (A : Three V) (u : Vec) : V :=
  A u (0,0) (1,1) - A u (0,1) (1,0) - A u (1,0) (0,1) + A u (1,1) (0,0)

/-- Antisymmetrize with factor 1/2. Subtract the three-form and the metric trace. -/
def project (X : Three V) (u v w : Vec) : V :=
  let A := skew X
  A u v w - (1/3 : ℂ) • (A u v w + A v w u + A w u v) -
    (1/3 : ℂ) • (g v w • tr A u - g u w • tr A v)

def swap (X : Three V) : Three V := fun u v w => X u.swap v.swap w.swap
def strand (X : Three V) (b : S) : Cubic V :=
  fun i j k => X (0,i) (1,j) (b,k) - X (1,i) (0,j) (b,k)
def sym (U : Cubic V) (i j k : S) : V :=
  (1/6 : ℂ) • (U i j k + U i k j + U j i k + U j k i + U k i j + U k j i)

private theorem binary : ∀ i : S, i = 0 ∨ i = 1 := by decide

/- Explicit change of basis. Applies to the raw input, with no symmetry assumption.
In particular both trace subtractions are accounted for before polarization. -/
set_option maxHeartbeats 12000000 in
theorem resolution (X : Three V) (a i c j b k : S) :
    project X (a,i) (c,j) (b,k) = (1/2 : ℂ) •
      (eps a c • sym (strand X b) i j k + eps i j • sym (strand (swap X) k) a c b) := by
  rcases binary a with rfl | rfl <;> rcases binary c with rfl | rfl <;>
    rcases binary i with rfl | rfl <;> rcases binary j with rfl | rfl <;>
    rcases binary b with rfl | rfl <;> rcases binary k with rfl | rfl <;>
    simp [project, tr, g, eps, skew, sym, strand, swap] <;> module

def mix (z : Z) (f : S → V) := z.1 • f 0 + z.2 • f 1
def diag (z : Z) (U : Cubic V) : V :=
  mix z fun i => mix z fun j => mix z fun k => U i j k
def R (X : Three V) (z : Z) (b : S) : V := diag z (strand X b)

theorem projected_R (X : Three V) (z : Z) (b : S) :
    R (project X) z b = R X z b := by
  unfold R diag mix strand
  simp only [resolution, eps, if_true, show (0:S) ≠ 1 by decide, show (1:S) ≠ 0 by decide,
    if_false, one_smul, neg_smul, zero_smul, sym, strand, swap, Prod.swap_prod_mk]
  module

def north : Z := (1,0)
def south : Z := (0,1)
def plus : Z := (1,1)
def minus : Z := (1,-1)

def recover (p q r s : V) (i j k : S) : V :=
  match i.val + j.val + k.val with
  | 0 => p
  | 1 => (1/6:ℂ) • (r - s - (2:ℂ) • q)
  | 2 => (1/6:ℂ) • (r + s - (2:ℂ) • p)
  | _ => q

theorem polarize (U : Cubic V) (i j k : S) :
    sym U i j k = recover (diag north U) (diag south U) (diag plus U) (diag minus U) i j k := by
  rcases binary i with rfl | rfl <;> rcases binary j with rfl | rfl <;>
    rcases binary k with rfl | rfl <;>
    simp [sym, recover, diag, mix, north, south, plus, minus] <;> module


private theorem metric_symm (u v : Vec) : g u v = g v u := by
  have e (i j : S) : eps i j = -eps j i := by
    rcases binary i with rfl | rfl <;> rcases binary j with rfl | rfl <;> simp [eps]
  unfold g
  rw [e u.1 v.1, e u.2 v.2, neg_mul_neg]

theorem project_skew (X : Three V) (u v w : Vec) :
    project X u v w = -project X v u w := by
  simp only [project, skew]
  module

theorem project_cyclic (X : Three V) (u v w : Vec) :
    project X u v w + project X v w u + project X w u v = 0 := by
  simp only [project]
  rw [metric_symm u w, metric_symm v u, metric_symm w v]
  module

set_option maxHeartbeats 800000 in
theorem project_trace (X : Three V) (u : Vec) : tr (project X) u = 0 := by
  obtain ⟨i,j⟩ := u
  rcases binary i with rfl | rfl <;> rcases binary j with rfl | rfl <;>
    simp [tr, project, g, eps, skew] <;> module

theorem project_twice (X : Three V) : project (project X) = project X := by
  have e : skew (project X) = project X := by
    funext u v w
    rw [skew, project_skew X v u w]
    module
  funext u v w
  change skew (project X) u v w - (1/3 : ℂ) •
    (skew (project X) u v w + skew (project X) v w u + skew (project X) w u v) -
    (1/3 : ℂ) • (g v w • tr (skew (project X)) u - g u w • tr (skew (project X)) v) = _
  rw [e, project_cyclic, project_trace, project_trace]
  simp

/-- A metric shift of T disappears for every value of the differentiated scalar. -/
theorem project_metric (X : Three V) (U : Vec → V) :
    project (fun u v w => X u v w + g v w • U u) = project X := by
  let Y : Three V := fun u v w => X u v w + g v w • U u
  have e (u v w) : skew Y u v w =
      skew X u v w + (1/2:ℂ) • (g v w • U u - g u w • U v) := by
    unfold skew Y
    module
  have t (u) : tr (skew Y) u = tr (skew X) u + (3/2:ℂ) • U u := by
    obtain ⟨i,j⟩ := u
    rcases binary i with rfl | rfl <;> rcases binary j with rfl | rfl <;>
      simp [tr, e, g, eps] <;> module
  funext u v w
  change project Y u v w = _
  simp only [project, e, t]
  rw [metric_symm u w, metric_symm v u, metric_symm w v]
  module

section Fields
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {A : Superalgebra D} {τ : Type*}
  (P : PointMultiplet A V τ)

def J (u : Vec) : V := P.J u.1 u.2
def d (u : Vec) : Module.End ℂ V := P.deriv u.1 u.2
def pz (z : Z) (a : S) : Module.End ℂ V := mix z (P.deriv a)
def jz (z : Z) (a : S) : V := mix z (P.J a)
def barz (z : Z) : Module.End ℂ V := mix z P.bar
def Tz (T : Vec → Vec → V) (z : Z) (a b : S) : V :=
  mix z fun i => mix z fun j => T (a,i) (b,j)

/-- The symmetric FZ stress identification in the rotated convention:
multiplying both physical variations by the common phase multiplies their
product by i. The trace equation will follow from PointMultiplet. -/
def Stress (T : Vec → Vec → V) (κ : ℝ) : Prop :=
  ∀ z a b, P.Q b (barz P z (jz P z a)) + P.Q a (barz P z (jz P z b)) =
    (2 * Complex.I * κ) • Tz T z a b + pz P z b (jz P z a) + pz P z a (jz P z b)

private theorem bb (i j : S) (v : V) :
    P.bar i (P.bar j v) + P.bar j (P.bar i v) = 0 := by
  apply P.detects
  intro f t
  simp only [map_add, P.hbar, Bool.not_not, map_zero]
  exact A.descent_dotted i j t _

private theorem dd (i j k l : S) (v : V) :
    P.deriv i j (P.deriv k l v) = P.deriv k l (P.deriv i j v) := by
  apply P.detects
  intro f t
  simp only [P.hd, A.deriv_pair i j k l]

private theorem Qd (b i j : S) (v : V) :
    P.Q b (P.deriv i j v) = P.deriv i j (P.Q b v) := by
  apply P.detects
  intro f t
  simp only [P.hd, P.hQ, A.undotted_deriv]

private theorem bz_sq (z : Z) (v : V) : barz P z (barz P z v) = 0 := by
  have h (i : S) : P.bar i (P.bar i v) = 0 := by
    have e := bb P i i v
    rw [← two_smul ℂ] at e
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero
  simp only [barz, mix, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, h]
  linear_combination (norm := module) (z.1 * z.2) • bb P 0 1 v

private theorem mixed_z (z : Z) (b : S) (v : V) :
    barz P z (P.Q b v) + P.Q b (barz P z v) = (2:ℂ) • pz P z b v := by
  simp only [barz, pz, mix, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  linear_combination (norm := module) z.1 • P.mixed b 0 v + z.2 • P.mixed b 1 v

theorem trace_z (z : Z) :
    P.Q 1 (barz P z (jz P z 0)) - P.Q 0 (barz P z (jz P z 1)) =
    (2:ℂ) • (pz P z 1 (jz P z 0) - pz P z 0 (jz P z 1)) := by
  have hj : P.Q 1 (jz P z 0) - P.Q 0 (jz P z 1) = barz P z P.Xstar := by
    simp only [jz, mix, barz, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    linear_combination (norm := module) z.1 • P.adj_eq 0 + z.2 • P.adj_eq 1
  have e := congrArg (barz P z) hj
  rw [map_sub, bz_sq] at e
  linear_combination (norm := module) mixed_z P z 1 (jz P z 0) - mixed_z P z 0 (jz P z 1) - e

variable {κ : ℝ} {T : Vec → Vec → V}

theorem mixed_stress (h : Stress P T κ) (z : Z) (a b : S) :
    P.Q b (barz P z (jz P z a)) =
      (Complex.I * κ) • Tz T z a b + (3/2:ℂ) • pz P z b (jz P z a) -
                                     (1/2:ℂ) • pz P z a (jz P z b) := by
  have e : P.Q b (barz P z (jz P z a)) - P.Q a (barz P z (jz P z b)) =
      (2:ℂ) • (pz P z b (jz P z a) - pz P z a (jz P z b)) := by
    rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl
    · simp
    · exact trace_z P z
    · linear_combination (norm := module) -trace_z P z
    · simp
  linear_combination (norm := module) (1/2:ℂ) • (h z a b + e)

private theorem pp (z : Z) (i k : S) (v : V) :
    pz P z i (pz P z k v) = pz P z k (pz P z i v) := by
  simp only [pz, mix, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  rw [dd P i 0 k 0, dd P i 0 k 1, dd P i 1 k 0, dd P i 1 k 1]
  module

private theorem Qp (z : Z) (b i : S) (v : V) :
    P.Q b (pz P z i v) = pz P z i (P.Q b v) := by
  simp only [pz, mix, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Qd]

def curl (z : Z) : V :=
  pz P z 1 (barz P z (jz P z 0)) - pz P z 0 (barz P z (jz P z 1))

def currentCurl (z : Z) : V := pz P z 1 (jz P z 0) - pz P z 0 (jz P z 1)
def stressCurl (T : Vec → Vec → V) (z : Z) (b : S) : V :=
  pz P z 1 (Tz T z 0 b) - pz P z 0 (Tz T z 1 b)

theorem vary_curl (h : Stress P T κ) (z : Z) (b : S) :
    P.Q b (curl P z) = (Complex.I * κ) • stressCurl P T z b +
      (3/2 : ℂ) • pz P z b (currentCurl P z) := by
  rw [curl, map_sub, Qp, Qp, mixed_stress P h, mixed_stress P h]
  simp only [map_sub, map_add, map_smul, stressCurl, currentCurl]
  rw [pp P z 1 b, pp P z 0 b, pp P z 1 0 (jz P z b)]
  module

/-- σ selects the orientation of the Hodge star. In either orientation its
eigenvalue on a pair of equal dotted slots is σ i. -/
def sign (o : Bool) : ℝ := if o then 1 else -1
def eigen (o : Bool) : ℂ := sign o * Complex.I
def coeff (o : Bool) (κ : ℝ) : ℝ := -3 * sign o / (4 * κ)

theorem eigen_sq (o : Bool) : eigen o * eigen o = -1 := by
  cases o <;> simp [eigen, sign]

theorem exact_coeff (o : Bool) (k : ℝ) :
    (coeff o k : ℂ) = 3 / (4 * Complex.I * k * eigen o) := by
  cases o <;> simp only [coeff, eigen, sign, Bool.false_eq_true, if_false, if_true,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_ofNat] <;>
    simp [div_neg, neg_div, show 4 * Complex.I * (k:ℂ) * Complex.I = -(4 * (k:ℂ)) by
      rw [show 4 * Complex.I * (k:ℂ) * Complex.I = 4 * k * (Complex.I * Complex.I) by ring,
        Complex.I_mul_I]; ring]

theorem relative (o : Bool) (hk : κ ≠ 0) :
    2 * (Complex.I * κ) * (coeff o κ : ℂ) * eigen o = 3/2 := by
  have hn : eigen o ≠ 0 := by
    intro h
    have e := eigen_sq o
    rw [h, zero_mul] at e
    norm_num at e
  rw [exact_coeff]
  have hi := Complex.I_ne_zero
  have h : (κ:ℂ) ≠ 0 := by exact_mod_cast hk
  field_simp
  ring

def exterior (u v : Vec) : V := d P u (J P v) - d P v (J P u)

/-- On two-forms, exchanging dotted slots gives +1 on the symmetric dotted
pair and -1 on the symmetric undotted pair. -/
def hodge (o : Bool) (B : Vec → Vec → V) (u v : Vec) :=
  eigen o • B (u.1,v.2) (v.1,u.2)

theorem hodge_sq (o : Bool) (B : Vec → Vec → V) (u v : Vec) :
    hodge o (hodge o B) u v = - B u v := by
  simp [hodge, smul_smul, eigen_sq]

def raw (o : Bool) (κ : ℝ) (T : Vec → Vec → V) : Three V :=
  fun u v w => d P u (T v w) + (coeff o κ : ℂ) • d P w (hodge o (exterior P) u v)

set_option maxHeartbeats 2000000 in
theorem raw_R (o : Bool) (k : ℝ) (T : Vec → Vec → V) (z : Z) (b : S) :
    R (raw P o k T) z b = -stressCurl P T z b -
      (2 * (coeff o k : ℂ) * eigen o) • pz P z b (currentCurl P z) := by
  simp only [R, diag, mix, strand, raw, d, hodge, exterior, J, stressCurl, Tz, currentCurl,
    pz, jz, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_sub, map_smul]
  module

/-- Physical Q_b(p^a barQ_z j_a) = - Q_rot,b(curl_rot). -/
theorem projected_variation (o : Bool) (hk : κ ≠ 0) (h : Stress P T κ) (z : Z) (b : S) :
    -P.Q b (curl P z) = (Complex.I * κ) • R (project (raw P o κ T)) z b := by
  rw [vary_curl P h, projected_R, raw_R, smul_sub, smul_neg, smul_smul,
    show Complex.I * κ * (2 * (coeff o κ : ℂ) * eigen o) = 3/2 by
      rw [← relative o hk]; ring]
  abel

end Fields

section Physical
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {A : Superalgebra D} {τ : Type*}
  (P : PointMultiplet A V τ)

/-- Remove the common charge phase, using p = -i∂ in the contraction. -/
def physicalCurl (z : Z) : V :=
  (-Complex.I) • (pz P z 1 (descentPhase⁻¹ • barz P z (jz P z 0)) -
    pz P z 0 (descentPhase⁻¹ • barz P z (jz P z 1)))

theorem physical_phase (z : Z) (b : S) :
    descentPhase⁻¹ • P.Q b (physicalCurl P z) = -P.Q b (curl P z) := by
  have hp : physicalCurl P z = (-Complex.I) • (descentPhase⁻¹ • curl P z) := by
    rw [physicalCurl, map_smul, map_smul, ← smul_sub, curl]
  rw [hp, map_smul, map_smul,
    smul_smul, smul_smul, show descentPhase⁻¹ * (-Complex.I) * descentPhase⁻¹ = -1 by
      have hn : descentPhase ≠ 0 := Complex.exp_ne_zero _
      rw [← descentPhase_sq]
      field_simp, neg_one_smul]

theorem physical_projection (o : Bool) {κ : ℝ} {T : Vec → Vec → V}
    (hk : κ ≠ 0) (h : Stress P T κ) (z : Z) (b : S) :
    descentPhase⁻¹ • P.Q b (physicalCurl P z) =
      (Complex.I * κ) • R (project (raw P o κ T)) z b :=
  (physical_phase P z b).trans (projected_variation P o hk h z b)

end Physical

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

section Analysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem smul_norm (c : ℂ) (U : Op H) : ‖c • U‖ = ‖c‖ * ‖U‖ := norm_smul c U

/-- The conjugate spatial kernel has multiplier conjugate at reversed transfer. -/
def reverseCut (p : LowPass) : LowPass where
  f := fun x => conj (p.f x)
  cont := p.cont.star
  integrable := by
    refine p.integrable.norm.mono' p.cont.star.aestronglyMeasurable ?_
    filter_upwards with x
    simp
  mass := by rw [integral_conj, p.mass, map_one]
  first := by simpa only [Complex.norm_conj] using p.first

private theorem integrable_orbit (T : Translations H) (p : LowPass) (r : ℝ) (U : Op H) :
    Integrable (fun x => p.f x • T.orbit U (r • x)) :=
  scaled_integrable (A := fun x => T.orbit U (r • x)) p.integrable
    ((T.differentiable U).continuous.comp (continuous_const.smul continuous_id))
    (fun _ => T.bound U _)

def filterOp (T : Translations H) (p : LowPass) (r : ℝ) : Module.End ℂ (Op H) where
  toFun U := p.cut (T.orbit U) r
  map_add' U V := by
    simp only [LowPass.cut, Translations.orbit, mul_add, add_mul, smul_add]
    exact integral_add (integrable_orbit T p r U) (integrable_orbit T p r V)
  map_smul' c U := by
    simp only [LowPass.cut, Translations.orbit, mul_smul_comm, smul_mul_assoc,
      RingHom.id_apply]
    simp_rw [smul_comm _ c]
    exact integral_smul _ _

def annulus (T : Translations H) (p : LowPass) (r s : ℝ) : Module.End ℂ (Op H) :=
  filterOp T p r - filterOp T p s

private theorem adj_mul (U V : Op H) :
    ContinuousLinearMap.adjoint (U * V) =
      ContinuousLinearMap.adjoint V * ContinuousLinearMap.adjoint U :=
  ContinuousLinearMap.adjoint_comp U V

/-- A real-linear map suffices for moving the adjoint through Bochner integration. -/
def adjR : Op H →L[ℝ] Op H where
  toFun U := ContinuousLinearMap.adjoint U
  map_add' := map_add _
  map_smul' c U := by
    simp only [RingHom.id_apply, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal]
  cont := ContinuousLinearMap.adjoint.continuous

theorem reversed (T : Translations H)
    (ht : ∀ x, ContinuousLinearMap.adjoint (T.L x) = T.R x)
    (p : LowPass) (r s : ℝ) (U : Op H) :
    annulus T p r s (ContinuousLinearMap.adjoint U) =
      ContinuousLinearMap.adjoint (annulus T (reverseCut p) r s U) := by
  have e (a : ℝ) : filterOp T p a (ContinuousLinearMap.adjoint U) =
      ContinuousLinearMap.adjoint (filterOp T (reverseCut p) a U) := by
    change (∫ x, p.f x • T.orbit (ContinuousLinearMap.adjoint U) (a • x)) =
      adjR (∫ x, (reverseCut p).f x • T.orbit U (a • x))
    rw [← adjR.integral_comp_comm (integrable_orbit T (reverseCut p) a U)]
    apply integral_congr_ae
    filter_upwards with x
    change _ = ContinuousLinearMap.adjoint (conj (p.f x) • T.orbit U (a • x))
    have h (y) : ContinuousLinearMap.adjoint (T.R y) = T.L y := by
      rw [← ht y, ContinuousLinearMap.adjoint_adjoint]
    rw [map_smulₛₗ, starRingEnd_self_apply]
    simp only [Translations.orbit, adj_mul, h, ht, mul_assoc]
  simp only [annulus, LinearMap.sub_apply, e, map_sub]

def anti (B : Op H) : Op H →L[ℂ] Op H :=
  ContinuousLinearMap.mul ℂ _ B + (ContinuousLinearMap.mul ℂ _).flip B

omit [CompleteSpace H] in
theorem anti_apply (B U : Op H) : anti B U = B * U + U * B := rfl

theorem move_charge (T : Translations H) (p : LowPass) (r s : ℝ)
    (B U : Op H) (hl : ∀ x, Commute B (T.L x)) (hr : ∀ x, Commute B (T.R x)) :
    annulus T p r s (anti B U) = anti B (annulus T p r s U) := by
  have e (a : ℝ) : filterOp T p a (anti B U) = anti B (filterOp T p a U) := by
    change (∫ x, p.f x • T.orbit (anti B U) (a • x)) =
      anti B (∫ x, p.f x • T.orbit U (a • x))
    rw [← (anti B).integral_comp_comm (integrable_orbit T p a U)]
    apply integral_congr_ae
    filter_upwards with x
    rw [map_smul]
    simp only [Translations.orbit, anti_apply, mul_add, add_mul]
    rw [← mul_assoc B, ← mul_assoc B, (hl _).eq, mul_assoc (T.L _) B,
      ← mul_assoc _ U B, mul_assoc _ B (T.R _), (hr _).eq, ← mul_assoc _ (T.R _) B]
  simp only [annulus, LinearMap.sub_apply, e, map_sub]

end Analysis

theorem reverse_phase (k : Momentum) (r : ℝ) :
    (∫ x, (reverseCut unitCut).f x *
      Complex.exp ((↑⟪coordinates.symm (r • x), k⟫_ℝ : ℂ) * Complex.I)) =
      conj (multiplier (r • (-k))) := by
  rw [← transfer_phase, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [reverseCut, inner_neg_right, ← Complex.exp_conj]

theorem reversed_support {E : ℝ} (he : 0 < E) (m : ℕ) (k : Momentum)
    (hout : ‖k‖ ≤ E / 2^(2*(m+1)) ∨ 2 * (E / 2^(2*m)) ≤ ‖k‖) :
    conj (multiplier (shellRadius E m • (-k))) -
    conj (multiplier (shellRadius E (m+1) • (-k))) = 0 := by
  rw [← map_sub, shell_support he m (-k) (by simpa only [norm_neg] using hout), map_zero]
def axis (i : Fin 4) : Spacetime := fun j => if i = j then 1 else 0

/-- Covariant Pauli coordinates in the order used in bispinor. -/
def spin (f : Fin 4 → V) (u : Vec) : V :=
  if u.1 = u.2 then
    if u.1 = 0 then f 0 + f 3 else f 0 - f 3
  else
    if u.1 = 0 then f 1 - Complex.I • f 2 else f 1 + Complex.I • f 2

def cart (f : Vec → V) (i : Fin 4) : V :=
  if i = 0 then (1/2:ℂ) • (f (0,0) + f (1,1))
  else if i = 1 then (1/2:ℂ) • (f (0,1) + f (1,0))
  else if i = 2 then (Complex.I/2) • (f (0,1) - f (1,0))
  else (1/2:ℂ) • (f (0,0) - f (1,1))

def cart3 (X : Three V) (i j k : Fin 4) : V :=
  cart (fun u => cart (fun v => cart (fun w => X u v w) k) j) i

private theorem four : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem cart_spin (f : Fin 4 → V) (i : Fin 4) : cart (spin f) i = f i := by
  rcases four i with rfl | rfl | rfl | rfl <;> simp [cart, spin] <;>
    try module
  rw [show f 1 - Complex.I • f 2 - (f 1 + Complex.I • f 2) =
    (-2 * Complex.I) • f 2 by module, smul_smul,
    show Complex.I / 2 * (-2 * Complex.I) = 1 by
      rw [show Complex.I / 2 * (-2 * Complex.I) = -(Complex.I * Complex.I) by ring]
      simp, one_smul]

theorem spin_cart (f : Vec → V) (u : Vec) : spin (cart f) u = f u := by
  obtain ⟨i,j⟩ := u
  have h : Complex.I * (Complex.I / 2) = -(1/2 : ℂ) := by
    rw [← mul_div_assoc, Complex.I_mul_I, neg_div]
  rcases binary i with rfl | rfl <;> rcases binary j with rfl | rfl <;>
    simp [spin, cart, smul_smul, h] <;> module

private theorem map_cart (L : V →ₗ[ℂ] W) (f : Vec → V) (i : Fin 4) :
    L (cart f i) = cart (fun u => L (f u)) i := by
  unfold cart
  split_ifs <;> simp only [map_smul, map_add, map_sub]

private theorem map_spin (L : V →ₗ[ℂ] W) (f : Fin 4 → V) (u : Vec) :
    L (spin f u) = spin (fun i => L (f i)) u := by
  unfold spin
  split_ifs <;> simp only [map_smul, map_add, map_sub]

/-- Convert a two-form back from Pauli coordinates. -/
def cart2 (B : Vec → Vec → V) (i j : Fin 4) : V := cart (fun u => cart (B u) j) i

/-- Check the Lorentzian Hodge operator in real coordinates. For σ = +1,
(*B)₀₁ = B₂₃ and (*B)₂₃ = -B₀₁, with the two cyclic permutations. -/
theorem hodge_cart (o : Bool) (B : Vec → Vec → V) (h : ∀ u v, B u v = -B v u) :
    cart2 (hodge o B) 0 1 = (sign o : ℂ) • cart2 B 2 3 ∧
    cart2 (hodge o B) 0 2 = (sign o : ℂ) • cart2 B 3 1 ∧
    cart2 (hodge o B) 0 3 = (sign o : ℂ) • cart2 B 1 2 ∧
    cart2 (hodge o B) 2 3 = -(sign o : ℂ) • cart2 B 0 1 ∧
    cart2 (hodge o B) 3 1 = -(sign o : ℂ) • cart2 B 0 2 ∧
    cart2 (hodge o B) 1 2 = -(sign o : ℂ) • cart2 B 0 3 := by
  have h0 (u : Vec) : B u u = 0 := by
    have e : (2 : ℂ) • B u u = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp (h u u)
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero
  have hI : Complex.I * eigen o = -(sign o : ℂ) := by
    rw [eigen, mul_left_comm, Complex.I_mul_I, mul_neg_one]
  have he : Complex.I / 2 * eigen o = -(sign o : ℂ) / 2 := by
    rw [div_mul_eq_mul_div, hI]
  have hi : Complex.I / 2 * ((1/2:ℂ) * eigen o) = -(sign o : ℂ) / 4 := by
    rw [mul_left_comm, he]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [cart2, cart, hodge, show (0:Fin 4) ≠ 1 by decide,
      show (1:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 0 by decide,
      show (2:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 0 by decide,
      show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide,
      if_true, if_false, h0, h (1,1) (0,0), h (1,1) (0,1), h (1,1) (1,0),
      h (1,0) (0,0), h (1,0) (0,1), h (0,1) (0,0), smul_add, smul_sub, smul_neg,
      smul_zero, smul_smul, he, hi] <;>
    (try simp only [eigen]) <;> module

section Compression
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {A : Superalgebra D} {τ : Type*}
  {P : PointMultiplet A V τ} {cut : ℝ → Op H} {E : ℝ}
  {r : EnergyCut (A.P 0) cut} {he : 0 ≤ E} {T : Vec → Vec → V}

def OddField (M : PointMultiplet A V τ) (v : V) : Prop := ∀ f, M.smear f false v = 0

omit [CompleteSpace H] in
theorem curl_odd (M : PointMultiplet A V τ) (z : Z) : OddField M (curl M z) := by
  intro f
  simp only [curl, pz, barz, jz, mix, LinearMap.add_apply, LinearMap.smul_apply,
    map_sub, map_add, map_smul, M.hd, M.hbar, Bool.not_false, M.hJ, if_true,
    map_zero, smul_zero, add_zero, sub_zero]

/-- Physical data on one energy band. read is the linear compression map.
Only unvaried J and T have reality inputs. The charge rule is imposed on
odd fields generally, before applying the shell filters. -/
structure Band (M : PointMultiplet A V τ) (R₀ : EnergyCut (A.P 0) cut)
    (h : 0 ≤ E) (T : Vec → Vec → V) where
  trans : Translations H
  dual : ∀ x, ContinuousLinearMap.adjoint (trans.L x) = trans.R x
  left : ∀ a x, Commute (A.cutQ R₀ h a) (trans.L x)
  right : ∀ a x, Commute (A.cutQ R₀ h a) (trans.R x)
  read : V →ₗ[ℂ] Op H
  current : ∀ u, ContinuousLinearMap.adjoint (read (J M u)) = read (J M u.swap)
  stress : ∀ u v, ContinuousLinearMap.adjoint (read (T u v)) = read (T u.swap v.swap)
  derivative : ∀ i v, HasLineDerivAt ℝ (trans.orbit (read v))
      (read (cart (fun u => d M u v) i)) 0 (axis i)
  charge : ∀ a v, OddField M v → read (M.Q a v) =
    descentPhase • anti (A.cutQ R₀ h a) (read v)

variable (B : Band P r he T)

theorem adjoint_charge (a : S) (v : V) (hv : OddField P v) :
    ContinuousLinearMap.adjoint (B.read (P.Q a v)) =
      conj descentPhase • anti (A.cutBar r he a) (ContinuousLinearMap.adjoint (B.read v)) := by
  rw [B.charge a v hv, map_smulₛₗ, anti_apply, map_add, adj_mul, adj_mul,
    A.cut_adjoint, anti_apply, add_comm]

theorem adjoint_derivative {v w : V} (h : ContinuousLinearMap.adjoint (B.read v) = B.read w)
    (i : Fin 4) :
    ContinuousLinearMap.adjoint (B.read (cart (fun u => d P u v) i)) =
      B.read (cart (fun u => d P u w) i) := by
  have e (x) : adjR (B.trans.orbit (B.read v) x) = B.trans.orbit (B.read w) x := by
    have hr : ContinuousLinearMap.adjoint (B.trans.R x) = B.trans.L x := by
      rw [← B.dual, ContinuousLinearMap.adjoint_adjoint]
    change ContinuousLinearMap.adjoint _ = _
    rw [Translations.orbit, adj_mul, adj_mul, hr, h, B.dual, ← mul_assoc]
    rfl
  have h₁ := B.derivative i v
  have h₂ := B.derivative i w
  unfold HasLineDerivAt at h₁ h₂
  have h₃ := adjR.hasFDerivAt.comp_hasDerivAt 0 h₁
  simp only [Function.comp_def, e] at h₃
  exact h₃.unique h₂


theorem adjoint_d {v w : V} (h : ContinuousLinearMap.adjoint (B.read v) = B.read w)
    (u : Vec) :
    ContinuousLinearMap.adjoint (B.read (d P u v)) = B.read (d P u.swap w) := by
  have e (y : V) (t : Vec) :
      B.read (d P t y) = spin (fun i => B.read (cart (fun l => d P l y) i)) t := by
    rw [← map_spin, spin_cart]
  rw [e v u, e w u.swap]
  obtain ⟨i,j⟩ := u
  rcases binary i with rfl | rfl <;> rcases binary j with rfl | rfl <;>
    simp [spin, map_smulₛₗ, adjoint_derivative B h, sub_eq_add_neg]

theorem adjoint_F (o : Bool) (u v : Vec) :
    ContinuousLinearMap.adjoint (B.read (hodge o (exterior P) u v)) =
      B.read (hodge o (exterior P) u.swap v.swap) := by
  have hc : conj (eigen o) = -eigen o := by simp [eigen]
  simp only [hodge, exterior, map_smul, map_sub, map_smulₛₗ, hc, Prod.swap_prod_mk,
    adjoint_d B (B.current _)]
  rw [neg_smul, ← smul_neg, neg_sub]
  rfl

theorem adjoint_raw (o : Bool) (k : ℝ) (u v w : Vec) :
    ContinuousLinearMap.adjoint (B.read (raw P o k T u v w)) =
      B.read (swap (raw P o k T) u v w) := by
  simp only [raw, swap, map_add, map_smul, map_smulₛₗ, Complex.conj_ofReal,
    adjoint_d B (B.stress _ _), adjoint_d B (adjoint_F B o _ _)]

end Compression

section Reality
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem real_project (L : V →ₗ[ℂ] Op H) (X : Three V)
    (h : ∀ u v w, ContinuousLinearMap.adjoint (L (X u v w)) = L (swap X u v w))
    (u v w : Vec) :
    ContinuousLinearMap.adjoint (L (project X u v w)) = L (project X u.swap v.swap w.swap) := by
  have hs (x y z : Vec) : ContinuousLinearMap.adjoint (L (skew X x y z)) =
      L (skew X x.swap y.swap z.swap) := by
    simp [skew, map_smulₛₗ, h, swap, map_ofNat]
  have ht (x : Vec) : ContinuousLinearMap.adjoint (L (tr (skew X) x)) =
      L (tr (skew X) x.swap) := by
    simp only [tr, map_add, map_sub, hs, Prod.swap_prod_mk]
    abel
  have hg (x y : Vec) : conj (g x y) = g x.swap y.swap := by
    simp [g, eps, mul_comm, apply_ite (conj : ℂ → ℂ)]
  simp only [project, map_sub, map_add, map_smul, map_smulₛₗ, hg, hs, ht]
  simp [map_ofNat]

private theorem real_cart (f g : Vec → Op H)
    (h : ∀ u, ContinuousLinearMap.adjoint (f u) = g u.swap) (i : Fin 4) :
    ContinuousLinearMap.adjoint (cart f i) = cart g i := by
  rcases four i with rfl | rfl | rfl | rfl <;>
    simp [cart, map_smulₛₗ, h, map_ofNat, add_comm]
  module

theorem real_tensor (L : V →ₗ[ℂ] Op H) (X : Three V)
    (h : ∀ u v w, ContinuousLinearMap.adjoint (L (X u v w)) = L (swap X u v w))
    (i j k : Fin 4) :
    ContinuousLinearMap.adjoint (L (cart3 (project X) i j k)) = L (cart3 (project X) i j k) := by
  simp only [cart3, map_cart]
  apply real_cart
  intro u
  apply real_cart
  intro v
  exact real_cart _ _ (real_project L X h u v) k
end Reality

/-- The four spinors used to extract all cubic coefficients. -/
def sampled (z : Z) : Prop := z = north ∨ z = south ∨ z = plus ∨ z = minus

section Norms
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem recover_bound {p q r s : Op H} {M : ℝ} (hp : ‖p‖ ≤ M) (hq : ‖q‖ ≤ M)
    (hr : ‖r‖ ≤ M) (hs : ‖s‖ ≤ M) (i j k : S) :
    ‖recover p q r s i j k‖ ≤ M := by
  have hn := (norm_nonneg p).trans hp
  unfold recover
  split
  · exact hp
  · rw [smul_norm, Complex.norm_div, norm_one, Complex.norm_ofNat]
    have h := norm_sub_le (r - s) ((2:ℂ) • q)
    rw [smul_norm, Complex.norm_ofNat] at h
    linarith [norm_sub_le r s]
  · rw [smul_norm, Complex.norm_div, norm_one, Complex.norm_ofNat]
    have h := norm_sub_le (r + s) ((2:ℂ) • p)
    rw [smul_norm, Complex.norm_ofNat] at h
    linarith [norm_add_le r s]
  · exact hq

private theorem strand_bound (L : V →ₗ[ℂ] Op H) (X : Three V) {M : ℝ}
    (h : ∀ z, sampled z → ∀ b, ‖L (R X z b)‖ ≤ M) (b i j k : S) :
    ‖L (sym (strand X b) i j k)‖ ≤ M := by
  have e (p q r s : V) :
      L (recover p q r s i j k) = recover (L p) (L q) (L r) (L s) i j k := by
    unfold recover
    split <;> simp only [map_smul, map_sub, map_add]
  rw [polarize, e]
  exact recover_bound (h north (.inl rfl) b) (h south (.inr (.inl rfl)) b)
    (h plus (.inr (.inr (.inl rfl))) b) (h minus (.inr (.inr (.inr rfl))) b) i j k

private theorem eps_bound {U : Op H} {M : ℝ} (h : ‖U‖ ≤ M) (a c : S) :
    ‖eps a c • U‖ ≤ M := by
  have hn := (norm_nonneg U).trans h
  unfold eps
  split_ifs <;> simp [h, hn]

private theorem cart_bound (f : Vec → Op H) {M : ℝ} (h : ∀ u, ‖f u‖ ≤ M) (i : Fin 4) :
    ‖cart f i‖ ≤ M := by
  have a (u v) : ‖f u + f v‖ ≤ M + M :=
    (norm_add_le _ _).trans (add_le_add (h u) (h v))
  have s (u v) : ‖f u - f v‖ ≤ M + M :=
    (norm_sub_le _ _).trans (add_le_add (h u) (h v))
  have half (U : Op H) (hu : ‖U‖ ≤ M + M) : (1/2:ℝ) * ‖U‖ ≤ M := by linarith
  unfold cart
  split_ifs <;> simp only [smul_norm, Complex.norm_div, Complex.norm_I, norm_one,
    Complex.norm_ofNat]
  · exact half _ (a (0,0) (1,1))
  · exact half _ (a (0,1) (1,0))
  · exact half _ (s (0,1) (1,0))
  · exact half _ (s (0,0) (1,1))

/-- No separate operator-norm hypothesis for a Cartesian tensor component. -/
theorem project_bound (L : V →ₗ[ℂ] Op H) (X : Three V) {M : ℝ}
    (h : ∀ z, sampled z → ∀ b, ‖L (R X z b)‖ ≤ M)
    (h' : ∀ z, sampled z → ∀ b, ‖L (R (swap X) z b)‖ ≤ M)
    (i j k : Fin 4) : ‖L (cart3 (project X) i j k)‖ ≤ M := by
  simp only [cart3, map_cart]
  apply cart_bound
  rintro ⟨a,l⟩
  apply cart_bound
  rintro ⟨c,m⟩
  apply cart_bound
  rintro ⟨b,n⟩
  rw [resolution, map_smul, map_add, map_smul, map_smul, smul_norm,
    Complex.norm_div, norm_one, Complex.norm_ofNat]
  have e := (norm_add_le _ _).trans (add_le_add
    (eps_bound (strand_bound L X h b l m n) a c)
    (eps_bound (strand_bound L (swap X) h' n a c b) l m))
  linarith

end Norms

section AdjointPolarization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem adjoint_R (L : V →ₗ[ℂ] Op H) (X : Three V)
    (h : ∀ u v w, ContinuousLinearMap.adjoint (L (X u v w)) = L (swap X u v w))
    (z : Z) (b : S) :
    ContinuousLinearMap.adjoint (L (R X z b)) = L (R (swap X) (conj z.1, conj z.2) b) := by
  simp only [R, diag, mix, strand, map_add, map_sub, map_smul, map_smulₛₗ, h]

theorem adjoint_annulus (T : Translations H)
    (ht : ∀ x, ContinuousLinearMap.adjoint (T.L x) = T.R x)
    (L : V →ₗ[ℂ] Op H) (X : Three V)
    (h : ∀ u v w, ContinuousLinearMap.adjoint (L (X u v w)) = L (swap X u v w))
    (p : LowPass) (r s : ℝ) (z : Z) (hz : sampled z) (b : S) :
    ‖annulus T p r s (L (R (swap X) z b))‖ =
    ‖annulus T (reverseCut p) r s (L (R X z b))‖ := by
  have e : (conj z.1, conj z.2) = z := by
    rcases hz with rfl | rfl | rfl | rfl <;> simp [north, south, plus, minus]
  have a := adjoint_R L X h z b
  rw [e] at a
  rw [← a, reversed T ht, ContinuousLinearMap.adjoint.norm_map]

end AdjointPolarization

section Shell
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {A : Superalgebra D} {τ : Type*}
  {P : PointMultiplet A V τ} {cut : ℝ → Op H} {E : ℝ}
  {r : EnergyCut (A.P 0) cut} {he : 0 ≤ E} {T : Vec → Vec → V}
  (B : Band P r he T) {κ : ℝ}

/-- XuGap's c₁, inclusive of the descent phase already in P.bar. -/
def descended (M : PointMultiplet A V τ) (z : Z) : V :=
  (-1 / (2 * M.cX)) • curl M z

omit [CompleteSpace H] in
theorem north_curl (M : PointMultiplet A V τ) (f : τ) :
    M.smear f true (descended M north) = (M.fz f).curl := by
  simp [descended, north, curl, pz, barz, jz, mix, M.hd, M.hbar, M.hJ,
    FZ.curl, FZ.a, FZ.c₁, M.common, smul_sub]

omit [CompleteSpace H] in
theorem restore (M : PointMultiplet A V τ) (hx : M.cX ≠ 0) (z : Z) :
    curl M z = (-2 * M.cX) • descended M z := by
  rw [descended, smul_smul, show -2 * M.cX * (-1 / (2 * M.cX)) = 1 by field_simp, one_smul]

theorem phase_norm : ‖descentPhase‖ = 1 := by
  rw [descentPhase, ← Complex.ofReal_ofNat 4, ← Complex.ofReal_div, Complex.norm_exp_ofReal_mul_I]

/-- The raw variation is an anticommutator including both cut charges. -/
theorem variation_annulus (p : LowPass) (a b : ℝ) (i : S) (z : Z) :
    ‖annulus B.trans p a b (B.read (P.Q i (curl P z)))‖ ≤
      4 * Real.sqrt E * ‖annulus B.trans p a b (B.read (curl P z))‖ := by
  rw [B.charge i _ (curl_odd P z), map_smul, move_charge _ _ _ _ _ _ (B.left i) (B.right i),
    smul_norm, phase_norm, one_mul, anti_apply]
  have h := (A.op_norm r he i).1
  have e := variation_bound _ _ (annulus B.trans p a b (B.read (curl P z)))
    (show ‖(-1:ℂ)‖ ≤ 1 by simp) h h
  rw [neg_one_smul, sub_neg_eq_add, show 2 * (Real.sqrt E + Real.sqrt E) =
      4 * Real.sqrt E by ring] at e
  exact e

def loss (cX : ℂ) (κ : ℝ) := 4 * ‖-2 * cX‖ / |κ|

theorem loss_nonneg (cX : ℂ) (k : ℝ) : 0 ≤ loss cX k := by
  unfold loss
  positivity

theorem one_hand (o : Bool) (hx : P.cX ≠ 0) (hk : κ ≠ 0) (h : Stress P T κ)
    (p : LowPass) (a b : ℝ) (z : Z) (i : S) :
    ‖annulus B.trans p a b (B.read (R (raw P o κ T) z i))‖ ≤
      loss P.cX κ * Real.sqrt E * ‖annulus B.trans p a b (B.read (descended P z))‖ := by
  have e := projected_variation P o hk h z i
  rw [projected_R] at e
  have a₁ := variation_annulus B p a b i z
  have h₁ := congrArg (fun v => ‖annulus B.trans p a b (B.read v)‖) e
  simp only [map_neg, map_smul, norm_neg, smul_norm, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, one_mul] at h₁
  rw [h₁, restore P hx z, map_smul, map_smul, smul_norm] at a₁
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hk)
  refine a₁.trans_eq ?_
  unfold loss
  field_simp
  ring

/-- Odd input from C7 for a single annulus. No assumption on an even curl,
its variation, a stress derivative or a projected component. -/
def OddEstimate (p : LowPass) (a b M : ℝ) : Prop :=
  ∀ z, sampled z → ‖annulus B.trans p a b (B.read (descended P z))‖ ≤ M

def tensor (o : Bool) (k : ℝ) (i j l : Fin 4) : Op H :=
  B.read (cart3 (project (raw P o k T)) i j l)

theorem hermitian (o : Bool) (k : ℝ) (i j l : Fin 4) :
    ContinuousLinearMap.adjoint (tensor B o k i j l) = tensor B o k i j l :=
  real_tensor B.read _ (adjoint_raw B o k) i j l

theorem both_hands (o : Bool) (hx : P.cX ≠ 0) (hk : κ ≠ 0) (h : Stress P T κ)
    (p : LowPass) (a b M : ℝ)
    (hf : OddEstimate B p a b M) (hr : OddEstimate B (reverseCut p) a b M)
    (i j l : Fin 4) :
    ‖annulus B.trans p a b (tensor B o κ i j l)‖ ≤ loss P.cX κ * Real.sqrt E * M := by
  apply project_bound ((annulus B.trans p a b).comp B.read) (raw P o κ T)
  · intro z hz t
    exact (one_hand B o hx hk h p a b z t).trans
      (mul_le_mul_of_nonneg_left (hf z hz)
        (mul_nonneg (loss_nonneg _ _) (Real.sqrt_nonneg _)))
  · intro z hz t
    rw [LinearMap.comp_apply, adjoint_annulus B.trans B.dual B.read _
      (adjoint_raw B o κ) p a b z hz t]
    exact (one_hand B o hx hk h (reverseCut p) a b z t).trans
      (mul_le_mul_of_nonneg_left (hr z hz)
        (mul_nonneg (loss_nonneg _ _) (Real.sqrt_nonneg _)))

/-- β = τ/E. The C7 bound E^(7/2) sqrt(β) τ has an integer E power
when written as E³ τ sqrt(τ). -/
def oddSize (C E t : ℝ) : ℝ := C * E^3 * t * Real.sqrt t

theorem shell_square (o : Bool) (hx : P.cX ≠ 0) (hk : κ ≠ 0) (h : Stress P T κ)
    (p : LowPass) (a b C t : ℝ) (ht : 0 ≤ t)
    (hf : OddEstimate B p a b (oddSize C E t))
    (hr : OddEstimate B (reverseCut p) a b (oddSize C E t))
    (i j l : Fin 4) :
    ‖annulus B.trans p a b (tensor B o κ i j l)‖^2 ≤
      (loss P.cX κ * C)^2 * E^7 * t^3 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (both_hands B o hx hk h p a b _ hf hr i j l) 2).trans_eq ?_
  unfold oddSize
  simp only [mul_pow, Real.sq_sqrt he, Real.sq_sqrt ht]
  ring

def ShellInput (C : ℝ) : Prop :=
  ∀ m : ℕ, let t := E / 2^(2*m)
           let a := shellRadius E m
           let b := shellRadius E (m+1)
           OddEstimate B unitCut a b (oddSize C E t) ∧
             OddEstimate B (reverseCut unitCut) a b (oddSize C E t)

theorem dyadic (o : Bool) (hx : P.cX ≠ 0) (hk : κ ≠ 0) (h : Stress P T κ)
    {C : ℝ} (hc : ShellInput B C) (i j l : Fin 4) (m : ℕ) :
    ‖unitCut.cut (B.trans.orbit (tensor B o κ i j l)) (shellRadius E m) -
      unitCut.cut (B.trans.orbit (tensor B o κ i j l)) (shellRadius E (m+1))‖^2 ≤
        (loss P.cX κ * C)^2 * E^7 * (E / 2^(2*m))^3 :=
  shell_square B o hx hk h unitCut _ _ C (E / 2^(2*m)) (by positivity)
    (hc m).1 (hc m).2 i j l
end Shell

section Divergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {A : Superalgebra D} {τ : Type*}
  (P : PointMultiplet A V τ)

def partialField (i : Fin 4) : Module.End ℂ V := cart (d P) i

theorem partial_apply (i : Fin 4) (v : V) :
    partialField P i v = cart (fun u => d P u v) i := by
  unfold partialField cart
  split_ifs <;> simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]

def divergence : (Fin 4 → V) →ₗ[ℂ] V where
  toFun f := ∑ i, partialField P i (f i)
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum]

private theorem d_range (u : Vec) (v : V) :
    d P u v ∈ LinearMap.range (divergence P) := by
  let N := LinearMap.range (divergence P)
  have h (i : Fin 4) : cart (fun t => d P t v) i ∈ N := by
    refine ⟨fun j => if i = j then v else 0, ?_⟩
    change (∑ j, partialField P j (if i = j then v else 0)) = _
    simp [apply_ite (partialField P _)]
    exact partial_apply P i v
  rw [← spin_cart (fun t => d P t v) u]
  unfold spin
  split_ifs
  · exact N.add_mem (h 0) (h 3)
  · exact N.sub_mem (h 0) (h 3)
  · exact N.sub_mem (h 1) (N.smul_mem _ (h 2))
  · exact N.add_mem (h 1) (N.smul_mem _ (h 2))

private theorem cart_mem (N : Submodule ℂ V) (f : Vec → V) (hf : ∀ u, f u ∈ N)
    (i : Fin 4) : cart f i ∈ N := by
  unfold cart
  split_ifs <;> apply N.smul_mem <;> first
    | exact N.add_mem (hf _) (hf _)
    | exact N.sub_mem (hf _) (hf _)

private theorem project_mem (N : Submodule ℂ V) (X : Three V) (h : ∀ u v w, X u v w ∈ N)
    (u v w : Vec) : project X u v w ∈ N := by
  have hs (a b c) : skew X a b c ∈ N := N.smul_mem _ (N.sub_mem (h _ _ _) (h _ _ _))
  have ht (a) : tr (skew X) a ∈ N := N.add_mem
    (N.sub_mem (N.sub_mem (hs _ _ _) (hs _ _ _)) (hs _ _ _)) (hs _ _ _)
  exact N.sub_mem (N.sub_mem (hs _ _ _)
    (N.smul_mem _ (N.add_mem (N.add_mem (hs _ _ _) (hs _ _ _)) (hs _ _ _))))
    (N.smul_mem _ (N.sub_mem (N.smul_mem _ (ht _)) (N.smul_mem _ (ht _))))

/-- Four real coordinate differentiations suffice, with all coefficients
and the Hodge star absorbed into the primitives. -/
theorem field_divergence (o : Bool) (κ : ℝ) (T : Vec → Vec → V) (i j l : Fin 4) :
    ∃ f : Fin 4 → V, (∑ m, partialField P m (f m)) =
      cart3 (project (raw P o κ T)) i j l := by
  change cart3 (project (raw P o κ T)) i j l ∈ LinearMap.range (divergence P)
  unfold cart3
  apply cart_mem
  intro u
  apply cart_mem
  intro v
  apply cart_mem
  intro w
  apply project_mem
  intro a b c
  exact (LinearMap.range (divergence P)).add_mem (d_range P a (T b c))
    ((LinearMap.range (divergence P)).smul_mem _ (d_range P c (hodge o (exterior P) a b)))
end Divergence

abbrev Index := Fin 4 × Fin 4 × Fin 4
abbrev DerivIndex := Fin 4 × Index

section Assembly
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {A : Superalgebra D} {τ : Type*}
  {P : PointMultiplet A V τ} {cut : ℝ → Op H} {E : ℝ}
  {r : EnergyCut (A.P 0) cut} {he : 0 ≤ E} {T : Vec → Vec → V}
  (B : Band P r he T) {κ : ℝ}

def component (o : Bool) (k : ℝ) (i : Index) : Op H := tensor B o k i.1 i.2.1 i.2.2

def gradient (o : Bool) (k : ℝ) (j : DerivIndex) : Op H :=
  B.read (partialField P j.1
    (cart3 (project (raw P o k T)) j.2.1 j.2.2.1 j.2.2.2))

theorem tensor_band (o : Bool) (hx : P.cX ≠ 0) (hk : κ ≠ 0) (h : Stress P T κ)
    {C : ℝ} (hc : ShellInput B C) (i : Index) :
    Nonempty (TensorBand B.trans (component B o κ i) (gradient B o κ) E (loss P.cX κ * C)) := by
  obtain ⟨f,hf⟩ := field_divergence P o κ T i.1 i.2.1 i.2.2
  have hder (m : Fin 4) (v : V) : HasLineDerivAt ℝ (B.trans.orbit (B.read v))
      (B.read (partialField P m v)) 0 (axis m) := by
    rw [partial_apply]
    exact B.derivative m v
  refine ⟨{
    derivatives := fun m => ⟨(m,i), hder m _⟩
    count := 4
    U := fun m => B.read (f m)
    B := fun m => B.read (partialField P m (f m))
    v := axis
    directions := fun m => hder m (f m)
    divergence := ?_
    shell := dyadic B o hx hk h hc i.1 i.2.1 i.2.2
  }⟩
  unfold component tensor
  rw [← hf, map_sum]

/-- Sum all smaller annuli. The innermost cut vanishes by the derived
divergence and XuGap.ZeroTransfer. -/
theorem low_cut (o : Bool) (hx : P.cX ≠ 0) (hk : κ ≠ 0) (h : Stress P T κ)
    {C : ℝ} (hc : ShellInput B C) (hc0 : 0 ≤ C) (hE : 0 < E) (i : Index) (m : ℕ) :
    ‖unitCut.cut (B.trans.orbit (component B o κ i)) (shellRadius E m)‖ ≤
      8/7 * (loss P.cX κ * C * E^5) * (1/2:ℝ)^(3*m) := by
  obtain ⟨w⟩ := tensor_band B o hx hk h hc i
  exact low_interpolation (mul_nonneg (loss_nonneg _ _) hc0) hE
    (TensorBand.control (grad := fun j _ => gradient B o κ j) w) m

end Assembly

section Smears
open Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {A : Superalgebra D} {τ : Type*}
  {P : PointMultiplet A V τ} {cut : ℝ → Op H} {E : ℝ}
  {r : EnergyCut (A.P 0) cut} {he : 0 ≤ E} {T : Vec → Vec → V}

/-- Combine the parity components on a real test. -/
def tested (M : PointMultiplet A V τ) (f : τ) (v : V) : Module.End ℂ D :=
  M.smear f false v + M.smear f true v

/-- Alternative underlying band data. Only compact smears of fields are
related to the common domain. No supersymmetry action on read is an input. -/
structure RealSmears (M : PointMultiplet A V τ) (R₀ : EnergyCut (A.P 0) cut)
    (h : 0 ≤ E) where
  trans : Translations H
  dual : ∀ x, ContinuousLinearMap.adjoint (trans.L x) = trans.R x
  left : ∀ a x, Commute (A.cutQ R₀ h a) (trans.L x)
  right : ∀ a x, Commute (A.cutQ R₀ h a) (trans.R x)
  read : V →ₗ[ℂ] Op H
  derivative : ∀ i v, HasLineDerivAt ℝ (trans.orbit (read v))
      (read (cart (fun u => d M u v) i)) 0 (axis i)
  moll : Mollifier
  test : ℕ → τ
  form : ∀ n v (x y : H),
    ⟪x, moll.test (trans.orbit (read v)) n y⟫_ℂ =
      ⟪R₀.core h x, tested M (test n) v (R₀.core h y)⟫_ℂ

structure Smears (M : PointMultiplet A V τ) (R₀ : EnergyCut (A.P 0) cut)
    (h : 0 ≤ E) (T : Vec → Vec → V) extends RealSmears M R₀ h where
  stress : ∀ n u v,
    CoreAdjoint (tested M (test n) (T u v)) (tested M (test n) (T u.swap v.swap))

variable (F : Smears P r he T)

def block (v : V) (n : ℕ) := F.moll.test (F.trans.orbit (F.read v)) n

theorem block_limit (v : V) : Tendsto (block F v) atTop (𝓝 (F.read v)) := by
  have h := F.moll.point (F.trans.differentiable (F.read v)).continuous (F.trans.bound _)
  rw [F.trans.origin] at h
  exact h

theorem block_dual (v w : V) (h : ∀ n,
    CoreAdjoint (tested P (F.test n) v) (tested P (F.test n) w)) :
    ContinuousLinearMap.adjoint (F.read v) = F.read w := by
  have e (n : ℕ) : ContinuousLinearMap.adjoint (block F v n) = block F w n := by
    ext y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
    unfold block
    rw [F.form, inner_conj_symm, F.form, h n]
  have t : Tendsto (fun n => ContinuousLinearMap.adjoint (block F v n)) atTop
      (𝓝 (ContinuousLinearMap.adjoint (F.read v))) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto _).comp (block_limit F v)
  exact tendsto_nhds_unique (t.congr' (Eventually.of_forall e)) (block_limit F w)

theorem block_charge (a : S) (v : V) (hv : OddField P v) (n : ℕ) :
    block F (P.Q a v) n = descentPhase • anti (A.cutQ r he a) (block F v n) := by
  have hq (x : H) : r.core he (A.cutQ r he a x) = A.Q a (r.core he x) :=
    Subtype.ext (A.preserve r he (r.core_fixed he x) a).1
  have hb (x : H) : r.core he (A.cutBar r he a x) = A.bar a (r.core he x) :=
    Subtype.ext (A.preserve r he (r.core_fixed he x) a).2
  have h (f : τ) : tested P f (P.Q a v) = A.undotted a true (tested P f v) := by
    simp only [tested, P.hQ, Bool.not_false, Bool.not_true, hv f, map_zero, add_zero, zero_add]
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, anti_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    inner_add_right, ← ContinuousLinearMap.adjoint_inner_left (A.cutQ r he a), A.cut_adjoint]
  unfold block
  rw [F.form, F.form, F.form, h, A.undotted_form, hq, hb]
  rfl

theorem point_charge (a : S) (v : V) (hv : OddField P v) :
    F.read (P.Q a v) = descentPhase • anti (A.cutQ r he a) (F.read v) := by
  have t := ((anti (A.cutQ r he a)).continuous.tendsto (F.read v)).comp (block_limit F v)
  exact tendsto_nhds_unique ((block_limit F _).congr'
    (Eventually.of_forall (block_charge F a v hv))) (t.const_smul descentPhase)

/-- A real mollifier, the tested multiplet and the stress reality suffice. -/
def from_smears : Band P r he T where
  trans := F.trans
  dual := F.dual
  left := F.left
  right := F.right
  read := F.read
  derivative := F.derivative
  charge := point_charge F
  stress u v := block_dual F _ _ (fun n => F.stress n u v)
  current u := by
    apply block_dual
    intro n
    simp only [tested, J, P.hJ, Bool.false_eq_true, if_false, if_true, add_zero]
    exact (P.fz (F.test n)).reality _ _

end Smears

section FZTensor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {A : Superalgebra D} {τ : Type*}
  (P : PointMultiplet A V τ)

/-- The commutator of the two odd variations on the even current. -/
def mixedCurrent (u v : Vec) : V :=
  (1/2:ℂ) • (P.Q v.1 (P.bar v.2 (J P u)) - P.bar v.2 (P.Q v.1 (J P u)))

/-- The symmetric stress component of the FZ multiplet, allowing an
arbitrary metric term χ. Identifying the physical stress still requires
the continuum stress normalization. -/
def fzTensor (k : ℝ) (χ : V) (u v : Vec) : V :=
  (2 * Complex.I * k)⁻¹ • (mixedCurrent P u v + mixedCurrent P v u) + g u v • χ

theorem fz_symmetric (k : ℝ) (χ : V) (u v : Vec) :
    fzTensor P k χ u v = fzTensor P k χ v u := by
  rw [fzTensor, fzTensor, metric_symm u v, add_comm (mixedCurrent P u v)]

theorem mixedCurrent_eq (u v : Vec) :
    mixedCurrent P u v = P.Q v.1 (P.bar v.2 (J P u)) - d P v (J P u) := by
  unfold mixedCurrent d
  linear_combination (norm := module) (-1/2:ℂ) • P.mixed v.1 v.2 (J P u)

theorem fz_stress {k : ℝ} (hk : k ≠ 0) (χ : V) : Stress P (fzTensor P k χ) k := by
  have h : (2 * Complex.I * k : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by exact_mod_cast hk)
  have pair (u v : Vec) : (2 * Complex.I * k) • fzTensor P k χ u v =
      (P.Q v.1 (P.bar v.2 (J P u)) - d P v (J P u)) +
      (P.Q u.1 (P.bar u.2 (J P v)) - d P u (J P v)) +
      (2 * Complex.I * k) • g u v • χ := by
    rw [fzTensor, smul_add, smul_inv_smul₀ h, mixedCurrent_eq, mixedCurrent_eq]
  intro z a b
  have e : (2 * Complex.I * k) • Tz (fzTensor P k χ) z a b =
      mix z (fun i => mix z fun j => (2 * Complex.I * k) • fzTensor P k χ (a,i) (b,j)) := by
    unfold Tz mix
    module
  rw [e]
  simp only [barz, pz, jz, mix, LinearMap.add_apply, LinearMap.smul_apply, pair,
    d, J, map_add, map_smul, g, eps, if_true, show (0:S) ≠ 1 by decide,
    show (1:S) ≠ 0 by decide, if_false]
  module

private theorem adj_scale {X Y : Module.End ℂ D} (h : CoreAdjoint X Y) (c : ℂ) :
    CoreAdjoint (c • X) (conj c • Y) := by
  intro x y
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right]
  rw [h]

private theorem adj_add {X Y U W : Module.End ℂ D} (h : CoreAdjoint X Y) (k : CoreAdjoint U W) :
    CoreAdjoint (X + U) (Y + W) := by
  intro x y
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h, k]

private theorem adj_odd {X Y U W : Module.End ℂ D} (h : CoreAdjoint X Y) (k : CoreAdjoint U W) :
    CoreAdjoint (gradedAction X true U) (gradedAction Y true W) := by
  rw [gradedAction_odd, gradedAction_odd, add_comm (Y * W)]
  exact adj_add (h.mul k) (k.mul h)

def nested (X Y Z : Module.End ℂ D) := gradedAction X true (gradedAction Y false Z)

private theorem adj_nested {X Y U W L N : Module.End ℂ D}
    (h : CoreAdjoint X Y) (k : CoreAdjoint U W) (m : CoreAdjoint L N) :
    CoreAdjoint (nested X U L) (-nested Y W N) := by
  unfold nested
  simpa only [map_neg] using adj_odd h (k.even m)

theorem physical_mixed (f : τ) (u v : Vec) :
    tested P f (mixedCurrent P u v) =
      (Complex.I/2) • (nested (A.Q v.1) (A.bar v.2) ((P.fz f).J u.1 u.2) -
        nested (A.bar v.2) (A.Q v.1) ((P.fz f).J u.1 u.2)) := by
  simp only [tested, mixedCurrent, J, map_smul, map_sub, P.hQ, P.hbar,
    Bool.not_false, Bool.not_true, P.hJ, if_true, Bool.false_eq_true, if_false,
    map_zero, smul_zero, sub_zero, add_zero, Superalgebra.undotted, Superalgebra.dotted,
    rotatedAction, LinearMap.smul_apply, smul_smul, descentPhase_sq, nested]
  module

private theorem neg_action (c : ℂ) (X : Module.End ℂ D) : (-c) • X = -(c • X) := by module

private theorem cancel_action (c : ℂ) (X Y : Module.End ℂ D) :
    (-c) • (-X + -Y) = c • (X + Y) := by module

theorem physical_mixed_adj (f : τ) (u v : Vec) :
    CoreAdjoint (tested P f (mixedCurrent P u v))
      (-tested P f (mixedCurrent P u.swap v.swap)) := by
  rw [physical_mixed, physical_mixed]
  have ha : CoreAdjoint (A.Q v.1) (A.bar v.1) := A.adj v.1
  have hb : CoreAdjoint (A.bar v.2) (A.Q v.2) := A.adj_bar v.2
  have hj := (P.fz f).reality u.1 u.2
  have e := adj_scale ((adj_nested ha hb hj).sub (adj_nested hb ha hj)) (Complex.I/2)
  rw [neg_sub_neg, map_div₀, Complex.conj_I, map_ofNat, neg_div, neg_action] at e
  exact e

theorem fz_core (k : ℝ) (χ : V) (f : τ) (hχ : CoreAdjoint (tested P f χ) (tested P f χ))
    (u v : Vec) :
    CoreAdjoint (tested P f (fzTensor P k χ u v))
      (tested P f (fzTensor P k χ u.swap v.swap)) := by
  have ht (x y : Vec) : tested P f (fzTensor P k χ x y) =
      (2 * Complex.I * k)⁻¹ •
        (tested P f (mixedCurrent P x y) + tested P f (mixedCurrent P y x)) +
      g x y • tested P f χ := by
    simp only [tested, fzTensor, map_add, map_smul]
    module
  have hg : conj (g u v) = g u.swap v.swap := by
    simp [g, eps, mul_comm, apply_ite (conj : ℂ → ℂ)]
  have e := adj_scale (adj_add (physical_mixed_adj P f u v) (physical_mixed_adj P f v u))
    (2 * Complex.I * k)⁻¹
  have a := adj_scale hχ (g u v)
  rw [hg] at a
  rw [map_inv₀, map_mul, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
    mul_neg, neg_mul, inv_neg, cancel_action] at e
  rw [ht, ht]
  exact adj_add e a

theorem trace_independent (o : Bool) (k : ℝ) (χ : V) :
    project (raw P o k (fzTensor P k χ)) = project (raw P o k (fzTensor P k 0)) := by
  have e : raw P o k (fzTensor P k χ) = fun u v w =>
      raw P o k (fzTensor P k 0) u v w + g v w • d P u χ := by
    funext u v w
    simp only [raw, fzTensor, smul_zero, add_zero, map_add, map_smul]
    abel
  rw [e]
  exact project_metric _ (fun u => d P u χ)

end FZTensor

section Conclusion
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {A : Superalgebra D} {τ : Type*}
  {P : PointMultiplet A V τ} {cut : ℝ → Op H} {E : ℝ}
  {r : EnergyCut (A.P 0) cut} {he : 0 ≤ E} {T : Vec → Vec → V}
  (F : Smears P r he T) {κ : ℝ}

/-- D1 at one band, with K independent of the band and the annulus.
The same tensor occurs in the FZ identity, the adjoint assertion, the
shell estimate and the upstream interpolation interface. -/
theorem projection_and_shell (o : Bool) (hk : κ ≠ 0) (h : Stress P T κ)
    {C : ℝ} (hc : ShellInput (from_smears F) C) (i : Index) :
    (coeff o κ : ℂ) = 3 / (4 * Complex.I * κ * eigen o) ∧
    (∀ z b, -P.Q b (curl P z) =
      (Complex.I * κ) • R (project (raw P o κ T)) z b) ∧
    let B := from_smears F
    let U := component B o κ i
    ContinuousLinearMap.adjoint U = U ∧
    (∀ m, ‖unitCut.cut (F.trans.orbit U) (shellRadius E m) -
            unitCut.cut (F.trans.orbit U) (shellRadius E (m+1))‖^2 ≤
        (loss P.cX κ * C)^2 * E^7 * (E / 2^(2*m))^3) ∧
    Nonempty (TensorBand F.trans U (gradient B o κ) E (loss P.cX κ * C)) := by
  have hx : P.cX ≠ 0 := by rw [← P.common (F.test 0)]; exact (P.fz _).nonzero
  exact ⟨exact_coeff o κ, projected_variation P o hk h,
    hermitian (from_smears F) o κ i.1 i.2.1 i.2.2,
    dyadic (from_smears F) o hx hk h hc i.1 i.2.1 i.2.2,
    tensor_band (from_smears F) o hx hk h hc i⟩
end Conclusion

section Constructed
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {A : Superalgebra D} {τ : Type*}
  {P : PointMultiplet A V τ} {cut : ℝ → Op H} {E : ℝ}
  {r : EnergyCut (A.P 0) cut} {he : 0 ≤ E}
  (F : RealSmears P r he) {κ : ℝ} (χ : V)
  (hχ : ∀ n, CoreAdjoint (tested P (F.test n) χ) (tested P (F.test n) χ))

def generated (k : ℝ) (hc : ∀ n, CoreAdjoint (tested P (F.test n) χ) (tested P (F.test n) χ)) :
    Smears P r he (fzTensor P k χ) where
  toRealSmears := F
  stress n u v := fz_core P k χ (F.test n) (hc n) u v

theorem constructed_band (o : Bool) (hk : κ ≠ 0) {C : ℝ}
    (hc : ShellInput (from_smears (generated F χ κ hχ)) C) (i : Index) :
    let B := from_smears (generated F χ κ hχ)
    ContinuousLinearMap.adjoint (component B o κ i) = component B o κ i ∧
    Nonempty (TensorBand F.trans (component B o κ i) (gradient B o κ) E (loss P.cX κ * C)) := by
  have a := projection_and_shell (generated F χ κ hχ) o hk (fz_stress P hk χ) hc i
  exact ⟨a.2.2.1, a.2.2.2.2⟩
end Constructed

section Family
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {A : Superalgebra D} {τ : Type*}
  (P : PointMultiplet A V τ) {cut : ℝ → Op H} (r : EnergyCut (A.P 0) cut)
  (T : Vec → Vec → V) (read : ℝ → V →ₗ[ℂ] Op H)

def values (o : Bool) (k : ℝ) (i : Index) (E : ℝ) :=
  read E (cart3 (project (raw P o k T)) i.1 i.2.1 i.2.2)

def gradients (o : Bool) (k : ℝ) (j : DerivIndex) (E : ℝ) :=
  read E (partialField P j.1 (cart3 (project (raw P o k T)) j.2.1 j.2.2.1 j.2.2.2))

/-- The uniform input fixes one C before choosing the energy and the shell.
No bound on D or its derivatives is included. -/
def UniformOdd (C e₀ : ℝ) : Prop :=
  ∀ E, ∀ h : 0 < E, E ≤ e₀ →
    ∃ F : Smears P r h.le T, F.read = read E ∧ ShellInput (from_smears F) C

/-- Matches the shells premise of XuGap.gap_of_tensor_shells. -/
theorem uniform_bands (o : Bool) {κ C e₀ : ℝ} (hk : κ ≠ 0) (h : Stress P T κ)
    (hc : 0 ≤ C) (hu : UniformOdd P r T read C e₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ E, 0 < E → E ≤ e₀ → ∃ U : Translations H,
      ∀ i, Nonempty (TensorBand U (values P T read o κ i E)
        (fun j => gradients P T read o κ j E) E K) := by
  refine ⟨loss P.cX κ * C, mul_nonneg (loss_nonneg _ _) hc, ?_⟩
  intro E hE he
  obtain ⟨F,hf,hs⟩ := hu E hE he
  refine ⟨F.trans, ?_⟩
  intro i
  unfold values gradients
  rw [← hf]
  exact (projection_and_shell F o hk h hs i).2.2.2.2
end Family

section ArbitraryTransfer
open Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {A : Superalgebra D} {τ : Type*}
  {P : PointMultiplet A V τ} {cut : ℝ → Op H} {E : ℝ}
  {r : EnergyCut (A.P 0) cut} {he : 0 ≤ E} {T : Vec → Vec → V}
  (B : Band P r he T) {κ : ℝ}

/-- One fixed smooth annulus shape, all radii in (0,E]. -/
def AllRadii (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ E →
    OddEstimate B unitCut (1/t) (4/t) (oddSize C E t) ∧
    OddEstimate B (reverseCut unitCut) (1/t) (4/t) (oddSize C E t)

theorem subannuli {C : ℝ} (hc : AllRadii B C) {t : ℝ} (ht : 0 < t) (hle : t ≤ E)
    (m : ℕ) :
    let a := shellRadius t m
    let b := shellRadius t (m+1)
    let M := oddSize C E (t / 2^(2*m))
    OddEstimate B unitCut a b M ∧ OddEstimate B (reverseCut unitCut) a b M := by
  have hp : 1 ≤ (2:ℝ)^(2*m) := one_le_pow₀ (by norm_num)
  have h := hc (t / 2^(2*m)) (by positivity) ((div_le_self ht.le hp).trans hle)
  have a : 1 / (t / 2^(2*m)) = shellRadius t m := by
    rw [div_div_eq_mul_div, one_mul, shellRadius]
  have b : 4 / (t / 2^(2*m)) = shellRadius t (m+1) := by
    rw [div_div_eq_mul_div, shellRadius, Nat.mul_add, Nat.mul_one, pow_add]
    ring
  rw [a, b] at h
  exact h

/-- Smooth low cut at an arbitrary transfer t, including removal of the
zero-transfer remainder. This is the second inequality of §7, lines 1113–1117. -/
theorem low_transfer (o : Bool) (hx : P.cX ≠ 0) (hk : κ ≠ 0) (h : Stress P T κ)
    {C : ℝ} (hc : AllRadii B C) (hc0 : 0 ≤ C) {t : ℝ} (ht : 0 < t) (hle : t ≤ E)
    (i : Index) :
    ‖unitCut.cut (B.trans.orbit (component B o κ i)) (1/t)‖ ≤
      8/7 * (loss P.cX κ * C * E^3 * Real.sqrt E * t * Real.sqrt t) := by
  have hE := ht.trans_le hle
  have hd : ShellInput B C := subannuli B hc hE le_rfl
  obtain ⟨w⟩ := tensor_band B o hx hk h hd i
  let U := fun m => unitCut.cut (B.trans.orbit (component B o κ i)) (shellRadius t m)
  have hz : Tendsto U atTop (𝓝 0) := by
    let q := TensorBand.control (grad := fun j _ => gradient B o κ j) w
    exact divergence_vanishes q.terms q.primitive
      (fun m => by unfold shellRadius; positivity) (radii_grow ht)
  let M := loss P.cX κ * C * E^3 * Real.sqrt E * t * Real.sqrt t
  have hm : 0 ≤ M := by
    have hn := loss_nonneg P.cX κ
    unfold M
    positivity
  have step (m : ℕ) : ‖U m - U (m+1)‖ ≤ M * (1/2:ℝ)^(3*m) := by
    have ha := subannuli B hc ht hle m
    refine le_of_sq_le_sq ?_ (by positivity)
    refine (shell_square B o hx hk h unitCut _ _ C (t / 2^(2*m)) (by positivity)
      ha.1 ha.2 i.1 i.2.1 i.2.2).trans_eq ?_
    unfold M
    rw [Nat.mul_comm 2 m, Nat.mul_comm 3 m, pow_mul, pow_mul, one_div, inv_pow]
    simp only [mul_pow, Real.sq_sqrt hE.le, Real.sq_sqrt ht.le]
    ring
  simpa only [U, M, shellRadius, Nat.mul_zero, pow_zero, mul_one] using
    low_shell_sum U hm step hz 0
end ArbitraryTransfer


#print axioms XuGap.D1.resolution
#print axioms XuGap.D1.projected_R
#print axioms XuGap.D1.polarize
#print axioms XuGap.D1.project_skew
#print axioms XuGap.D1.project_cyclic
#print axioms XuGap.D1.project_trace
#print axioms XuGap.D1.project_twice
#print axioms XuGap.D1.project_metric
#print axioms XuGap.D1.trace_z
#print axioms XuGap.D1.mixed_stress
#print axioms XuGap.D1.vary_curl
#print axioms XuGap.D1.eigen_sq
#print axioms XuGap.D1.exact_coeff
#print axioms XuGap.D1.relative
#print axioms XuGap.D1.hodge_sq
#print axioms XuGap.D1.raw_R
#print axioms XuGap.D1.projected_variation
#print axioms XuGap.D1.physical_phase
#print axioms XuGap.D1.physical_projection
#print axioms XuGap.D1.reversed
#print axioms XuGap.D1.anti_apply
#print axioms XuGap.D1.move_charge
#print axioms XuGap.D1.reverse_phase
#print axioms XuGap.D1.reversed_support
#print axioms XuGap.D1.cart_spin
#print axioms XuGap.D1.spin_cart
#print axioms XuGap.D1.hodge_cart
#print axioms XuGap.D1.curl_odd
#print axioms XuGap.D1.adjoint_charge
#print axioms XuGap.D1.adjoint_derivative
#print axioms XuGap.D1.adjoint_d
#print axioms XuGap.D1.adjoint_F
#print axioms XuGap.D1.adjoint_raw
#print axioms XuGap.D1.real_tensor
#print axioms XuGap.D1.project_bound
#print axioms XuGap.D1.adjoint_R
#print axioms XuGap.D1.adjoint_annulus
#print axioms XuGap.D1.north_curl
#print axioms XuGap.D1.restore
#print axioms XuGap.D1.phase_norm
#print axioms XuGap.D1.variation_annulus
#print axioms XuGap.D1.loss_nonneg
#print axioms XuGap.D1.one_hand
#print axioms XuGap.D1.hermitian
#print axioms XuGap.D1.both_hands
#print axioms XuGap.D1.shell_square
#print axioms XuGap.D1.dyadic
#print axioms XuGap.D1.partial_apply
#print axioms XuGap.D1.field_divergence
#print axioms XuGap.D1.tensor_band
#print axioms XuGap.D1.low_cut
#print axioms XuGap.D1.block_limit
#print axioms XuGap.D1.block_dual
#print axioms XuGap.D1.block_charge
#print axioms XuGap.D1.point_charge
#print axioms XuGap.D1.fz_symmetric
#print axioms XuGap.D1.mixedCurrent_eq
#print axioms XuGap.D1.fz_stress
#print axioms XuGap.D1.physical_mixed
#print axioms XuGap.D1.physical_mixed_adj
#print axioms XuGap.D1.fz_core
#print axioms XuGap.D1.trace_independent
#print axioms XuGap.D1.projection_and_shell
#print axioms XuGap.D1.constructed_band
#print axioms XuGap.D1.uniform_bands
#print axioms XuGap.D1.subannuli
#print axioms XuGap.D1.low_transfer
end XuGap.D1
