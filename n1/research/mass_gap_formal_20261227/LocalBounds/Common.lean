import LocalBounds.Continuum
import LocalBounds.Strong
import LocalBounds.Small

/-!
# Smooth domain membership from uniform weighted band bounds

This is the domain hypothesis of the small-region proof. The closedness
of the generator is used only after obtaining a strong limit in every
power by monotonicity of squared norms of the spectral prefixes.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
open Continuum

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} (s : Sector D)

private theorem graphLimit {x y : H} {w : ℕ → D}
    (hx : Tendsto (fun n => (w n : H)) atTop (𝓝 x))
    (hy : Tendsto (fun n => (s.energy (w n) : H)) atTop (𝓝 y)) :
    (x,y) ∈ s.G.graph := by
  have formal := LinearPMap.adjoint_isFormalAdjoint s.self.dense_domain
  rw [show s.G.adjoint = s.G from s.self] at formal
  have law (v : s.G.domain) : ⟪y,(v:H)⟫_ℂ = ⟪x,s.G v⟫_ℂ := by
    have a := hy.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (v:H)))
    have b := hx.inner (𝕜 := ℂ) (tendsto_const_nhds (x := s.G v))
    refine tendsto_nhds_unique (a.congr' (Eventually.of_forall fun n => ?_)) b
    obtain ⟨u,hu,hw⟩ := s.G.mem_graph_iff.mp (s.action (w n))
    simpa only [hu,hw] using formal u v
  have mem : x ∈ s.G.adjoint.domain := by
    apply (s.G.mem_adjoint_domain_iff x).mpr
    change Continuous (fun v : s.G.domain => ⟪x,s.G v⟫_ℂ)
    simp_rw [← law]
    exact continuous_const.inner continuous_subtype_val
  have h : (x,y) ∈ s.G.adjoint.graph :=
    s.G.adjoint.mem_graph_iff.mpr ⟨⟨x,mem⟩,rfl,LinearPMap.adjoint_apply_eq s.self.dense_domain _ law⟩
  rwa [show s.G.adjoint = s.G from s.self] at h

private theorem prefix_limit (w : ℕ → H) (C : ℝ) (bound : ∀ n, ‖w n‖ ≤ C)
    (parts : ∀ n m : ℕ, n ≤ m → s.P n (w m) = w n) :
    ∃ x, Tendsto w atTop (𝓝 x) := by
  have square (n m : ℕ) (h : n ≤ m) :
      ‖w m - w n‖^2 = ‖w m‖^2 - ‖w n‖^2 := by
    have hinner := s.cut.hermitian n (Nat.cast_nonneg _) (w m) (w n)
    rw [parts _ _ h,parts _ _ le_rfl] at hinner
    rw [norm_sub_sq (𝕜 := ℂ),← hinner,inner_self_eq_norm_sq]
    ring
  have mono : Monotone (fun n => ‖w n‖^2) := fun n m h =>
    sub_nonneg.mp ((square n m h) ▸ sq_nonneg (‖w m - w n‖))
  have upper : BddAbove (range (fun n => ‖w n‖^2)) :=
    ⟨C^2,by rintro _ ⟨n,rfl⟩; exact pow_le_pow_left₀ (norm_nonneg _) (bound n) _⟩
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr fun ε he => ?_
  let a := ⨆ n, ‖w n‖^2
  have lim : Tendsto (fun n => a - ‖w n‖^2) atTop (𝓝 0) := by
    simpa only [a,sub_self] using (tendsto_atTop_ciSup mono upper).const_sub a
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds (sq_pos_of_pos he))).exists
  refine ⟨n, fun m hm => ?_⟩
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) he.le).mp
  rw [square _ _ hm]
  exact lt_of_le_of_lt (sub_le_sub (le_ciSup upper m) le_rfl) hn

private def tower (v : H) (k n : ℕ) : D :=
  ((1 : Module.End ℂ D) + s.energy)^k <| s.cut.core (Nat.cast_nonneg n) v

private theorem tower_step (v : H) (k n : ℕ) :
    tower s v (k+1) n = tower s v k n + s.energy (tower s v k n) := by
  rw [tower,pow_succ',Module.End.mul_apply,LinearMap.add_apply,Module.End.one_apply]
  rfl

private theorem prefix_tower (v : H) (k n m : ℕ) (hn : n ≤ m) :
    s.P n (tower s v k m) = (tower s v k n : H) := by
  induction k with
  | zero =>
    simp only [tower,pow_zero,Module.End.one_apply]
    change s.P n (s.P m v) = s.P n v
    apply ext_inner_left ℂ
    intro x
    rw [← s.cut.hermitian n (Nat.cast_nonneg _),← s.cut.hermitian m (Nat.cast_nonneg _),
      s.nest (Nat.cast_nonneg _) (Nat.cast_le.mpr hn),s.cut.hermitian n (Nat.cast_nonneg _)]
  | succ k ih =>
    rw [tower_step,tower_step]
    change s.P n ((tower s v k m : H) + (s.energy (tower s v k m) : H)) = _
    rw [map_add,ih,s.cut.reduce n (Nat.cast_nonneg _)]
    have q : (⟨s.P n (tower s v k m),s.cut.domain n (Nat.cast_nonneg _) _⟩ : D) =
        tower s v k n := Subtype.ext ih
    rw [q]
    rfl

theorem Compose.smooth_domain (v : H)
    (bound : ∀ k : ℕ, ∃ C : ℝ, ∀ E (hE : 0 ≤ E),
      ‖(((1 : Module.End ℂ D) + s.energy)^k) (s.cut.core hE v)‖ ≤ C) : v ∈ D := by
  have lim (k : ℕ) : ∃ x : H, Tendsto (fun n => (tower s v k n : H)) atTop (𝓝 x) := by
    obtain ⟨C,hC⟩ := bound k
    exact prefix_limit s _ C (fun n => hC n (Nat.cast_nonneg _)) (prefix_tower s v k)
  choose w hw using lim
  have hzero : w 0 = v := by
    refine tendsto_nhds_unique (hw 0) ?_
    simpa only [tower,pow_zero,Module.End.one_apply] using s.exhaust v
  have step (k : ℕ) : (w k,w (k+1)-w k) ∈ s.G.graph := by
    refine graphLimit s (hw k) (((hw (k+1)).sub (hw k)).congr' (Eventually.of_forall fun n => ?_))
    rw [tower_step]
    exact add_sub_cancel_left _ _
  have full (j k : ℕ) : powerDomain s.G j (w k) := by
    induction j generalizing k with
    | zero => trivial
    | succ j ih =>
      obtain ⟨u,hu,hg⟩ := s.G.mem_graph_iff.mp (step k)
      change (u:H) = w k at hu
      change s.G u = w (k+1) - w k at hg
      rw [powerDomain,← hu]
      refine ⟨u.property,?_⟩
      change powerDomain s.G j ((u:H) + s.G u)
      rw [hu,hg,add_sub_cancel]
      exact ih (k+1)
  rw [s.smooth,← hzero]
  exact fun j => full j 0

#print axioms XuGap.Compose.smooth_domain
end XuGap
end

/-!
# From continuum translations to the vacuum and derivative data in D.2

Here m.U translates the arguments of the point forms. The group acting
on states will be x ↦ m.U (-x). In particular D3.vector is m.U, with
derivative -i P. No vacuum or derivative premises are added.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
open Hook Compose
open Continuum (Sector Motion Generators Ops)

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 140000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

theorem Compose.ambient_contract (m : Motion s) (x : X) : ‖m.U x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul,norm_eq_sqrt_re_inner (𝕜 := ℂ) (m.U x u),← ContinuousLinearMap.adjoint_inner_right,
    m.unitary,← ContinuousLinearMap.mul_apply,← m.add,neg_add_cancel,m.zero,ContinuousLinearMap.one_apply,
    ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

private theorem above (m : Motion s) {e : ℝ} (he : 0 ≤ e) (x : X) (v : H) :
    s.P e (m.U x (s.P e v)) = m.U x (s.P e v) := by
  apply s.cut.right _ he
  intro b hb
  have q := m.right b (he.trans_lt hb) x (s.P e v)
  rw [s.nest he hb.le] at q
  rw [← q,s.cut.idem _ (he.trans hb.le)]

theorem Compose.ambient_reduce (m : Motion s) {e : ℝ} (he : 0 ≤ e) (x : X) :
    Commute (s.P e) (m.U x) := by
  ext v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← s.cut.hermitian e he,← ContinuousLinearMap.adjoint_inner_left,m.unitary,
    ← above m he (-x) w,s.cut.hermitian e he,← m.unitary x,
    ContinuousLinearMap.adjoint_inner_left,s.cut.hermitian e he,above m he x]

theorem Compose.generator_band (g : Generators m) {b : ℝ} (hb : 0 ≤ b) (i : I)
    (u : D) (hu : s.P b u = (u : H)) :
    s.P b ((g.π i).act u) = ((g.π i).act u : H) ∧ ‖(g.π i).act u‖ ≤ b * ‖u‖ := by
  have act (a : ℝ) (ha : b < a) : s.cut.core (hb.trans ha.le) u = u := by
    apply Subtype.ext
    change s.P a u = (u:H)
    simpa only [hu] using s.nest hb ha.le u
  constructor
  · exact s.cut.right b hb _ fun a ha => by rw [g.reduce _ (hb.trans_lt ha),act _ ha]
  · have h : ∀ᶠ a in 𝓝[>] b, ‖(g.π i).act u‖ ≤ a * ‖u‖ := by
      filter_upwards [self_mem_nhdsWithin] with a (ha : b < a)
      have ha' := hb.trans_lt ha
      have q : s.right ha'.le (g.π i) u = ((g.π i).act u : H) := by
        change ((g.π i).act (s.cut.core ha'.le u) : H) = _
        rw [act a ha]
      have h' := ((s.right ha'.le (g.π i)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (g.cone a ha' i) (norm_nonneg _))
      rw [q] at h'
      exact h'
    exact ge_of_tendsto ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const ‖u‖) h

def Compose.velocity (g : Generators m) (v : D) (i : I) : H :=
  (-Complex.I) • ((g.π i).act v : H)

theorem Compose.full_derivative (g : Generators m) (v : D) (x : X) :
    HasFDerivAt (fun y => m.U y v)
      (((m.U x).restrictScalars ℝ).comp (tangent (velocity g v))) x := by
  refine strong_derivative m.U (ambient_contract m) m.add s.P s.exhaust m.tr m.right
    v _ ?_ x
  intro b hb i
  refine ⟨_,g.right b hb i,?_⟩
  rw [ContinuousLinearMap.smul_apply,map_smul,velocity,map_smul]
  change _ • s.P b ((g.π i).act (s.cut.core hb.le v)) = _ • s.P b ((g.π i).act v)
  rw [← g.reduce b hb,s.cut.idem b hb.le]

theorem Compose.ground_fixed (g : Generators m) (x : X) : m.U x s.Ω = (s.Ω:H) := by
  have hz : tangent (velocity g s.Ω) = 0 := by
    ext y
    rw [tangent_apply]
    apply Finset.sum_eq_zero
    intro i _
    have h := (generator_band g le_rfl i s.Ω (s.fix le_rfl)).2
    rw [zero_mul] at h
    rw [velocity,norm_le_zero_iff.mp h]
    simp
  have atPoint (t : ℝ) : HasDerivAt (fun z : ℝ => m.U (z • x) s.Ω) 0 t := by
    have r := (hasDerivAt_id' t).smul_const x
    rw [one_smul] at r
    simpa only [hz,ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_apply,Function.comp_def]
      using (full_derivative g s.Ω (t • x)).comp_hasDerivAt t r
  have h := is_const_of_deriv_eq_zero (fun t => (atPoint t).differentiableAt)
    (fun t => (atPoint t).deriv) 1 0
  simpa only [one_smul,zero_smul,m.zero,ContinuousLinearMap.one_apply] using h

theorem Compose.invariant_unique (g : Generators m) (v : H) (fixed : ∀ x, m.U x v = v) :
    v ∈ Submodule.span ℂ ({(s.Ω:H)} : Set H) := by
  have h (n : ℕ) : s.P n v ∈ Submodule.span ℂ ({(s.Ω:H)} : Set H) := by
    let u := s.cut.core (Nat.cast_nonneg n) v
    have cf : (fun x => m.U x u) = fun _ : X => s.P n v := by
      ext x
      change (m.U x * s.P n) v = _
      rw [← (ambient_reduce m (Nat.cast_nonneg n) x).eq,ContinuousLinearMap.mul_apply,fixed]
    have h0 := (full_derivative g u 0).hasLineDerivAt (e 0)
    rw [cf] at h0
    have k := h0.unique (show HasLineDerivAt ℝ (fun _ : X => s.P n v) 0 0 (e 0) from
      hasDerivAt_const _ _)
    have haxis : tangent (velocity g u) (e 0) = velocity g u 0 := by
      rw [tangent_apply]
      simp [e,Pi.single_apply,ite_smul]
    change m.U 0 (tangent (velocity g u) (e 0)) = 0 at k
    rw [m.zero,ContinuousLinearMap.one_apply,haxis,velocity,g.time] at k
    exact s.unique u (Subtype.ext ((smul_eq_zero.mp k).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)))
  exact (Submodule.span ℂ ({(s.Ω:H)} : Set H)).closed_of_finiteDimensional.mem_of_tendsto
    (s.exhaust v) (Eventually.of_forall h)

#print axioms XuGap.Compose.ambient_contract
#print axioms XuGap.Compose.ambient_reduce
#print axioms XuGap.Compose.generator_band
#print axioms XuGap.Compose.full_derivative
#print axioms XuGap.Compose.ground_fixed
#print axioms XuGap.Compose.invariant_unique
end XuGap
end

/-!
# Realizing D.2 on the common domain

All translation, normalization, uniqueness and weighted-domain hypotheses
come from the sector and its generators. Parity on the conjugate charges
and the energy follows from parity on the undotted generators.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Continuum (Sector Motion Generators Grading Ops)
open Compose

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

def Compose.vacuum (g : Generators m) : D3.Vacuum H where
  Ω := s.Ω
  unit := s.unit
  U x := m.U (-x)
  strong v := (m.strong v).comp continuous_neg
  zero := by rw [neg_zero,m.zero]
  add x y := by rw [neg_add,m.add]
  contract x := ambient_contract m _
  adj x v w := by rw [← ContinuousLinearMap.adjoint_inner_right,m.unitary]
  fixed x := ground_fixed g _
  unique v fixed := by
    obtain ⟨z,h⟩ := Submodule.mem_span_singleton.mp
      (invariant_unique g v (fun x => by simpa only [neg_neg] using fixed (-x)))
    exact ⟨z,h.symm⟩

theorem Compose.same_energy (g : Generators m) (A : Superalgebra D)
    (link : ∀ i, (g.π i).act = A.P i) : s.energy = A.P 0 := by
  rw [← link 0,g.time]
  rfl

theorem Compose.sector_cut (g : Generators m) (A : Superalgebra D)
    (link : ∀ i, (g.π i).act = A.P i) : EnergyCut (A.P 0) s.P := by
  rw [← same_energy g A link]
  exact s.cut

private theorem grading_pair (G : Grading s) : CoreAdjoint G.core G.core := by
  intro x y
  change ⟪G.Γ x,(y:H)⟫_ℂ = ⟪(x:H),G.Γ y⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right,G.self]

theorem Compose.odd_bar (G : Grading s) (A : Superalgebra D)
    (odd : ∀ i, G.core * A.Q i = -(A.Q i * G.core)) (i : Fin 2) :
    G.core * A.bar i = -(A.bar i * G.core) := by
  have h : CoreAdjoint (A.Q i) (A.bar i) := A.adj i
  refine (h.mul (grading_pair G)).unique ?_
  intro x y
  rw [LinearMap.neg_apply,inner_neg_right,← ((grading_pair G).mul h) x y,odd,
    LinearMap.neg_apply,inner_neg_left,neg_neg]

private theorem even_product {R : Type*} [Ring R] {g a b : R}
    (x : g*a = -(a*g)) (y : g*b = -(b*g)) : g*(a*b) = a*b*g := by
  rw [← mul_assoc,x,neg_mul,mul_assoc,y,mul_neg,neg_neg,mul_assoc]

theorem Compose.parity (G : Grading s) (A : Superalgebra D)
    (odd : ∀ i, G.core * A.Q i = -(A.Q i * G.core)) : D3.Parity (D3.weight A) G.core := by
  refine ⟨grading_pair G,?_,?_⟩
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact DFunLike.congr_fun G.square (v : H)
  · have term (i : Fin 2) :
        G.core * (A.Q i * A.bar i + A.bar i * A.Q i) =
          (A.Q i * A.bar i + A.bar i * A.Q i) * G.core := by
      rw [mul_add,add_mul,even_product (odd i) (odd_bar G A odd i),
        even_product (odd_bar G A odd i) (odd i)]
    have four : G.core * ((4:ℂ) • A.P 0) = ((4:ℂ) • A.P 0) * G.core := by
      rw [← A.trace,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => term i
    rw [mul_smul_comm,smul_mul_assoc] at four
    have h : G.core * A.P 0 = A.P 0 * G.core :=
      smul_right_injective _ (by norm_num : (4:ℂ) ≠ 0) four
    change (1 + A.P 0) * G.core = G.core * (1 + A.P 0)
    rw [add_mul,mul_add,h,one_mul,mul_one]

theorem Compose.units (g : Generators m) (A : Superalgebra D) (G : Grading s)
    (link : ∀ i, (g.π i).act = A.P i) (odd : ∀ i, G.core * A.Q i = -(A.Q i * G.core)) :
    D3.Units (vacuum g) A s.P G.core := by
  refine ⟨sector_cut g A link,parity G A odd,?_,?_⟩
  · intro z w
    simp only [D3.realCharge,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
      odd,odd_bar G A odd,smul_neg]
    abel
  · intro u t
    have h := (full_derivative g u 0).hasLineDerivAt t
    change HasLineDerivAt ℝ (fun x => m.U x u) (m.U 0 (tangent (velocity g u) t)) 0 t at h
    rw [m.zero,ContinuousLinearMap.one_apply,tangent_apply] at h
    have eval : (D3.momentum A t u : H) = ∑ i, (t i:ℂ) • (A.P i u : H) := by
      simp only [D3.momentum,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,
        Submodule.coe_smul_of_tower]
    change HasLineDerivAt ℝ (fun x => m.U (- -x) u) _ 0 t
    simp only [neg_neg,eval,Finset.smul_sum]
    have eq (i : Fin 4) : t i • velocity g u i =
        (-Complex.I) • ((t i:ℂ) • (A.P i u : H)) := by
      rw [velocity,link,← Complex.coe_smul,smul_comm]
    simp only [eq] at h
    exact h

theorem Compose.domain_of_sector (s : Sector D) (A : Superalgebra D)
    (energy : s.energy = A.P 0) (r : EnergyCut (A.P 0) s.P) : D3.EnergyDomain A r := by
  intro v h
  apply smooth_domain s v
  intro k
  obtain ⟨C,hC⟩ := h k
  refine ⟨C,fun E hE => ?_⟩
  rw [show 1 + s.energy = D3.weight A by rw [energy]; rfl]
  exact hC E hE

#print axioms XuGap.Compose.same_energy
#print axioms XuGap.Compose.sector_cut
#print axioms XuGap.Compose.odd_bar
#print axioms XuGap.Compose.parity
#print axioms XuGap.Compose.units
#print axioms XuGap.Compose.domain_of_sector
end XuGap
end

/-!
# Translations on closed field graphs

Compact tests are translated in the weak integral. This yields graph
covariance without requiring a bounded observable to preserve the core.
Parity commutes with translations by cyclicity of all field words.
-/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff ENat
namespace XuGap
open Continuum (Motion Sector Fields Tests Ops X)
open Compose

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4000

local notation "adj" => ContinuousLinearMap.adjoint
local notation "Op" H:max => H →L[ℂ] H
variable {H S Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup S] [Module ℝ S] {D : Submodule ℂ H} {s : Sector D}
  {m : Motion s} {t : Tests S}

private theorem move_add (m : Motion s) (x y : X) (v : D) :
    m.move (x+y) v = m.move x (m.move y v) :=
  Subtype.ext (DFunLike.congr_fun (m.add x y) (v : H))

private theorem unmoved (m : Motion s) (x : X) (v : D) :
    m.move x (m.move (-x) v) = v := by
  rw [← move_add,add_neg_cancel]
  exact Subtype.ext (DFunLike.congr_fun m.zero (v : H))

omit [CompleteSpace H] in
private theorem translated_test (t : Tests S) (f : t.compact) (y : X) :
    ∃ g : t.compact, (∀ x, t.val g x = t.val f (x-y)) ∧
      ∀ x ∈ tsupport (t.val g), x-y ∈ tsupport (t.val f) := by
  have hc : HasCompactSupport (fun x => t.val f (x-y)) :=
    (show HasCompactSupport (t.val f) from f.property).comp_homeomorph (Homeomorph.subRight y)
  obtain ⟨g,hg⟩ := t.full _ ((t.smooth f).comp (contDiff_id.sub contDiff_const)) hc
  refine ⟨⟨g,show HasCompactSupport (t.val g) from hg.symm ▸ hc⟩,congrFun hg,?_⟩
  change tsupport (t.val g) ⊆ (fun x => x-y) ⁻¹' tsupport (t.val f)
  apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))
  intro x hx
  exact subset_closure (show t.val f (x-y) ≠ 0 from by
    change t.val g x ≠ 0 at hx
    rwa [hg] at hx)

theorem Compose.shift_field (F : Fields m t Λ) (a : Λ) (f : t.compact) (y : X) :
    ∃ g : t.compact, (∀ x ∈ tsupport (t.val g), x-y ∈ tsupport (t.val f)) ∧
      ∀ v : D, F.smear a g (m.move (-y) v) = m.move (-y) (F.smear a f v) := by
  obtain ⟨g,hg,hs⟩ := translated_test t f y
  refine ⟨g,hs,fun v => ?_⟩
  apply ext_inner_left ℂ
  intro u
  have eq : ⟪u,m.move (-y) (F.smear a f v)⟫_ℂ =
      ⟪m.move y u,F.smear a f v⟫_ℂ := by
    change ⟪(u : H),m.U (-y) (F.smear a f v)⟫_ℂ = ⟪m.U y u,(F.smear a f v : H)⟫_ℂ
    rw [← m.unitary y,ContinuousLinearMap.adjoint_inner_right]
  rw [eq,F.weak,F.weak,← integral_add_right_eq_self _ y]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hg,add_sub_cancel_right,move_add,move_add,unmoved]

private theorem carries {A B : Ops D} {x : X}
    (h : ∀ v, B.act (m.move x v) = m.move x (A.act v)) :
    ∀ z ∈ A.closedGraph, (m.U x z.1,m.U x z.2) ∈ B.closedGraph := by
  have hc : IsClosed (B.closedGraph : Set (H × H)) := isClosed_closure
  refine closure_minimal ?_ (hc.preimage ((m.U x).prodMap (m.U x)).continuous)
  rintro _ ⟨v,rfl⟩
  exact subset_closure ⟨m.move x v,Prod.ext rfl (congrArg (fun w : D => (w:H)) (h v))⟩

private theorem shift_reduce {A B : Ops D} {x : X} {R : Op H}
    (h : ∀ v, B.act (m.move (-x) v) = m.move (-x) (A.act v))
    (hr : B.Reduces R R) : A.Reduces (m.U x * R * m.U (-x)) (m.U x * R * m.U (-x)) := by
  have hi (v : D) : A.act (m.move x v) = m.move x (B.act v) := by
    have k := h (m.move x v)
    rw [← move_add,neg_add_cancel] at k
    have k₀ : m.move 0 v = v := Subtype.ext (DFunLike.congr_fun m.zero (v : H))
    rw [k₀] at k
    rw [k,unmoved]
  have forward := carries (m := m) (x := -x) (A := A) (B := B) h
  have back := carries (m := m) (x := x) (A := B) (B := A) hi
  have step {L : Op H} (hl : B.Preserves L L) :
      A.Preserves (m.U x * L * m.U (-x)) (m.U x * L * m.U (-x)) :=
    fun z hz => back _ (hl _ (forward z hz))
  refine ⟨step hr.1,?_⟩
  have eq : adj (m.U x * R * m.U (-x)) = m.U x * adj R * m.U (-x) := by
    change adj (((m.U x).comp R).comp (m.U (-x))) = _
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
      m.unitary,m.unitary,neg_neg,mul_assoc]
    rfl
  rw [eq]
  exact step hr.2

private theorem commute_conjugate {G : Type*} [Monoid G] {a b r w : G}
    (h : a*b = 1) (c : Commute (b*r*a) w) : Commute r (a*w*b) := by
  have h₁ : a * (b * r * a) = r * a := by rw [← mul_assoc,← mul_assoc,h,one_mul]
  have h₂ : b * r * a * b = b * r := by rw [mul_assoc,h,mul_one]
  have u := congrArg (fun z => a*z*b) c.eq
  dsimp only at u
  rw [← mul_assoc a _ w,h₁,mul_assoc a (w * _),mul_assoc w _ b,h₂] at u
  change r * (a * w * b) = a * w * b * r
  simpa only [mul_assoc] using u

theorem Compose.shift_bounded (F : Fields m t Λ) (y : X) {O W : Set X}
    (shift : ∀ x, x-y ∈ O → x ∈ W) {B : Op H} (hb : B ∈ F.bounded O) :
    m.U (-y) * B * m.U y ∈ F.bounded W := by
  refine Fields.mem_bounded.mpr fun R hr => commute_conjugate
    (by rw [← m.add,neg_add_cancel,m.zero]) (Fields.mem_bounded.mp hb _ ?_)
  rintro _ ⟨a,f,hf,rfl⟩
  obtain ⟨g,hg,h⟩ := shift_field F a f y
  exact shift_reduce (m := m) (B := F.generator a g) h
    (hr _ ⟨a,g,fun x hx => shift x (hf (hg x hx)),rfl⟩)

theorem Compose.grading_motion (F : Fields m t Λ) (cyclic : F.EnergyCyclic)
    (fix : ∀ x, m.U x s.Ω = (s.Ω:H)) (y : X) : Commute F.grade.Γ (m.U (-y)) := by
  have step (a : Λ) (f : t.compact) (v : D) :
      F.grade.core (F.smear a f v) = Continuum.sign (F.parity a) • F.smear a f (F.grade.core v) :=
    DFunLike.congr_fun (F.homogeneous a f) v
  have h (w : List (Λ × t.compact)) :
      F.grade.core (m.move (-y) ((F.word w).act s.Ω)) =
        m.move (-y) (F.grade.core ((F.word w).act s.Ω)) := by
    induction w with
    | nil =>
      change F.grade.core (m.move (-y) s.Ω) = m.move (-y) (F.grade.core s.Ω)
      rw [show m.move (-y) s.Ω = s.Ω from Subtype.ext (fix _),
        show F.grade.core s.Ω = s.Ω from Subtype.ext F.grade.evenVac,
        show m.move (-y) s.Ω = s.Ω from Subtype.ext (fix _)]
    | cons a w ih =>
      obtain ⟨g,_,hg⟩ := shift_field F a.1 a.2 y
      rw [F.word_cons]
      change F.grade.core (m.move (-y) (F.smear a.1 a.2 ((F.word w).act s.Ω))) =
        m.move (-y) (F.grade.core (F.smear a.1 a.2 ((F.word w).act s.Ω)))
      rw [← hg,step,ih,hg,step]
      exact Subtype.ext (map_smul (m.U (-y)) _ _).symm
  apply ContinuousLinearMap.ext_on (F.cyclic cyclic)
  rintro _ ⟨w,rfl⟩
  exact congrArg (fun z : D => (z:H)) (h w)

#print axioms XuGap.Compose.shift_field
#print axioms XuGap.Compose.shift_bounded
#print axioms XuGap.Compose.grading_motion
end XuGap
end

/-!
# The local measurement on the same graded fields

A double cone is open, allowing strict enlargement of compact supports.
Strong locality of the bounded algebras is an explicit physical input.
The Ward variation closure below concerns the generating set, before
passing to closed graphs or to any operator in the bounded algebra.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
open Continuum (Motion Sector Generators Fields Tests Ops X Charges space box Apart)
open Compose

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

local notation "Op" H:max => H →L[ℂ] H
variable {H S Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup S] [Module ℝ S] {D : Submodule ℂ H} {s : Sector D}
  {m : Motion s} {t : Tests S} {g : Generators m} {F : Fields m t Λ}

def Compose.diamond (x : X) (r : ℝ) : Set X :=
  {z | |z 0 - x 0| + ‖space z - space x‖ < r}

private theorem norm_triangle {E : Type*} [NormedAddCommGroup E] (x y z : E) :
    ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (x-y) (y-z)

private theorem moved_diamond {x y z : X} {r : ℝ} (h : z-y ∈ diamond x r) :
    z ∈ diamond (x+y) r := by
  unfold diamond at *
  simp only [mem_setOf_eq,Pi.sub_apply,Pi.add_apply,map_sub,map_add] at *
  rw [show z 0-(x 0+y 0) = z 0-y 0-x 0 by abel,
    show space z-(space x+space y) = space z-space y-space x by abel]
  exact h

private theorem box_in {r : ℝ} (hr : 0 < r) : box r ⊆ diamond 0 (3*r) := by
  intro z hz
  change |z 0| ≤ r ∧ ‖space z‖ ≤ r at hz
  simpa only [diamond,mem_setOf_eq,Pi.zero_apply,map_zero,sub_zero] using
    (show |z 0| + ‖space z‖ < 3*r by linarith [hz.1,hz.2])

private theorem union_in (x y : X) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∃ k : ℝ, 0 < k ∧ diamond x r ⊆ diamond x k ∧ diamond y t ⊆ diamond x k := by
  let k := r+t+|y 0-x 0|+‖space y-space x‖
  refine ⟨k,by unfold k; positivity,fun z hz => ?_,fun z hz => ?_⟩
  · change _ + _ < r at hz
    exact hz.trans_le (by unfold k; linarith [abs_nonneg (y 0-x 0),norm_nonneg (space y-space x)])
  · change _ + _ < t at hz
    change |z 0-x 0| + ‖space z-space x‖ < k
    unfold k
    linarith [abs_sub_le (z 0) (y 0) (x 0),norm_triangle (space z) (space y) (space x)]

private theorem time_in (x : X) {r t : ℝ} (ht : |t| ≤ r) :
    diamond (x + D3.timeVec t) r ⊆ diamond x (2*r) := by
  have zero : space (D3.timeVec t) = 0 := by
    ext i
    change t * (if (0:Fin 4) = i.succ then (1:ℝ) else 0) = 0
    simp [Ne.symm (Fin.succ_ne_zero i)]
  have time : D3.timeVec t 0 = t := by simp [D3.timeVec,D3.coord]
  intro z hz
  unfold diamond at *
  simp only [mem_setOf_eq,Pi.add_apply,time,map_add,zero,add_zero] at *
  have l := abs_sub_le (z 0) (x 0+t) (x 0)
  rw [add_sub_cancel_left] at l
  linarith

theorem Compose.diamond_apart {x y : X} {r t : ℝ}
    (h : ∃ i : Fin 3, r+t+|x 0-y 0| < |x i.succ-y i.succ|) :
    Apart (diamond x r) (diamond y t) := by
  obtain ⟨i,hi⟩ := h
  have hxy : |x i.succ-y i.succ| ≤ ‖space x-space y‖ := PiLp.norm_apply_le (space x-space y) i
  intro u hu v hv
  change _ + _ < r at hu
  change _ + _ < t at hv
  have a := norm_triangle (space x) (space u) (space y)
  rw [norm_sub_rev (space x) (space u)] at a
  have b := abs_sub_le (x 0) (y 0) (v 0)
  rw [abs_sub_comm (y 0) (v 0)] at b
  linarith [norm_triangle (space u) (space v) (space y),abs_sub_le (u 0) (x 0) (v 0)]

def Compose.strong_local (F : Fields m t Λ) : Prop :=
  ∀ O W, Apart O W → ∀ B ∈ F.bounded O, ∀ A ∈ F.observations W, Commute B A

def Compose.super_local (F : Fields m t Λ) (q : Charges g F.grade) : Prop :=
  ∀ x r, 0 < r → ∀ a (f : t.compact), tsupport (t.val f) ⊆ diamond x r →
    ∀ z w, D3.realCharge q.physical z w * F.smear a f -
      Continuum.sign (F.parity a) • (F.smear a f * D3.realCharge q.physical z w)
      ∈ Ops.act '' F.generators (diamond x r)

theorem Compose.charge_units (q : Charges g F.grade) :
    D3.Units (vacuum g) q.physical s.P F.grade.core := by
  apply units g q.physical F.grade (fun _ => rfl)
  intro i
  exact eq_neg_of_add_eq_zero_left (congrArg Ops.act (q.odd i))

theorem Compose.bounded_generated (F : Fields m t Λ) (O : Set X) (B : Op H) :
    B ∈ F.bounded O ↔ D3.Generated (Ops.act '' F.generators O) B := by
  constructor
  · intro h R hr
    exact Fields.mem_bounded.mp h R fun A ha => hr _ ⟨A,ha,rfl⟩
  · intro h
    refine Fields.mem_bounded.mpr fun R hr => h R ?_
    rintro _ ⟨A,ha,rfl⟩
    exact hr _ ha

def Compose.net (F : Fields m t Λ) (q : Charges g F.grade) (cyclic : F.EnergyCyclic)
    (locality : strong_local F) (ward : super_local F q) :
    D3.PhysicalNet (vacuum g) q.physical F.grade.core where
  grading := F.grade.Γ
  grading_on _ := rfl
  invariant := grading_motion F cyclic (ground_fixed g)
  fields x r := Ops.act '' F.generators (diamond x r)
  full x r := F.bounded (diamond x r)
  directed x _ hr y _ ht := by
    obtain ⟨k,hk,hx,hy⟩ := union_in x y hr ht
    exact ⟨x,k,hk,Fields.isotony hx,Fields.isotony hy⟩
  covariance x r _ B hb y := by
    change m.U (-y) * B * m.U (- -y) ∈ F.bounded (diamond (x+y) r)
    rw [neg_neg]
    exact shift_bounded F y (fun _ hx => moved_diamond hx) hb
  isotony x _ _ _ ht := Fields.isotony (time_in x ht)
  generation x r _ := bounded_generated F (diamond x r)
  cyclicFields K hc hΩ hi := F.cyclic_fields cyclic K hc hΩ fun r hr A ha => by
    obtain ⟨a,f,hf,rfl⟩ := ha
    exact hi 0 (3*r) (by positivity) _ ⟨_,⟨a,f,hf.trans (box_in hr),rfl⟩,rfl⟩
  locality_even _ _ _ _ _ _ sep B hb A ha he :=
    (locality _ _ (diamond_apart sep) B hb A (Fields.mem_observations.mpr ⟨ha,he⟩)).eq
  graded x r hr _ ha := by
    obtain ⟨_,⟨a,f,hf,rfl⟩,rfl⟩ := ha
    refine ⟨Continuum.sign (F.parity a),?_,?_,ward x r hr a f hf⟩
    · cases F.parity a <;> simp [Continuum.sign]
    · change F.smear a f * F.grade.core = _ • (F.grade.core * F.smear a f)
      rw [F.homogeneous,smul_smul]
      cases F.parity a <;> simp [Continuum.sign]
  dual _ _ _ _ ha := by
    obtain ⟨A,_,rfl⟩ := ha
    exact ⟨_,A.pair⟩
  affiliated _ _ _ _ ha _ h := by
    obtain ⟨A,ha,rfl⟩ := ha
    exact (Fields.affiliated ha h).1

theorem Compose.measure (F : Fields m t Λ) (q : Charges g F.grade) (cyclic : F.EnergyCyclic)
    (locality : strong_local F) (ward : super_local F q) :
    D6.Measurement s.P (s.Ω : H)
      (fun r => D3.EvenLocal ((net F q cyclic locality ward).probes 0 r)) D3.measurementCost :=
  D3.lift_measurement (charge_units q) (domain_of_sector s q.physical q.time.symm _)
    (net F q cyclic locality ward) (fun _ => 0)

#print axioms XuGap.Compose.diamond_apart
#print axioms XuGap.Compose.charge_units
#print axioms XuGap.Compose.bounded_generated
#print axioms XuGap.Compose.measure
end XuGap
end
