import XuGap.ChargeBounds
import LocalBounds.Hook
import LocalBounds.Lift

/-!
# Xu v2 §7 and Appendix E on one family of spectral cuts

The indices are the actual triples of D.1.  Both the insertion and the
translation charge come from the same real distribution.  The two radii
regimes use the same dyadic differences, with *no* hypothesis of a Ward
expansion, a complementary exhaustion, a tail bound or a bootstrap estimate.
-/

noncomputable section
open Filter Topology MeasureTheory Set Asymptotics
open scoped InnerProductSpace
namespace XuGap
namespace Compose
end Compose
open Hook Compose

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : Submodule ℂ H} {G : Module.End ℂ U} {P : ℝ → Op H}

private theorem cutAdj (r : EnergyCut G P) {x : ℝ} (hx : 0 < x) :
    ContinuousLinearMap.adjoint (P x) = P x := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, r.hermitian x hx.le]

omit [CompleteSpace H] in
private theorem nested (r : EnergyCut G P) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    P b * P a = P a := by
  apply ContinuousLinearMap.ext
  intro v
  have hv := r.core_fixed ha.le v
  exact r.of_powers (ha.le.trans hab) (ψ := r.core ha.le v) ‖r.core ha.le v‖
    (fun n => (r.low_powers ha.le hv n).2.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hab _) (norm_nonneg _)))

private theorem nested' (r : EnergyCut G P) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    P a * P b = P a := by
  have h := congrArg ContinuousLinearMap.adjoint (nested r ha hab)
  change ContinuousLinearMap.adjoint ((P b).comp (P a)) = _ at h
  rw [ContinuousLinearMap.adjoint_comp,cutAdj r ha,cutAdj r (ha.trans_le hab)] at h
  exact h

private theorem orthogonal (r : EnergyCut G P) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousLinearMap.adjoint (P b - P a) * (P b - P a) = P b - P a ∧
    (P b - P a) * P b = P b - P a := by
  have hb := ha.trans_le hab
  rw [map_sub,cutAdj r hb,cutAdj r ha,mul_sub,sub_mul,nested r hb le_rfl,nested' r ha hab,
    sub_mul,nested r ha hab,nested r ha le_rfl,sub_self,sub_zero]
  exact ⟨rfl,rfl⟩

private theorem contraction {Q : Op H} (hq : ContinuousLinearMap.adjoint Q * Q = Q) :
    ‖Q‖ ≤ 1 := by
  have hh : ‖ContinuousLinearMap.adjoint Q * Q‖ = ‖Q‖ * ‖Q‖ :=
    ContinuousLinearMap.norm_adjoint_comp_self _
  rw [hq] at hh
  nlinarith [sq_nonneg (‖Q‖ - 1)]

omit [CompleteSpace H] in
/-- Strong completeness already follows from density and the high-energy
inequality of EnergyCut. No PVM summation axiom is used. -/
theorem Compose.strong (r : EnergyCut G P) (dense : Dense (U : Set H)) (v : H) :
    Tendsto (fun x => P x v) atTop (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨w,hwv,hw⟩ := Metric.dense_iff.mp dense v (ε / 4) (by positivity)
  let u : U := ⟨w,hw⟩
  rw [Metric.mem_ball, dist_comm,dist_eq_norm] at hwv
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (4 * ‖G u‖ / ε)] with x hx hx'
  have hc := (P x).le_of_opNorm_le (r.contract x hx.le) (v-w)
  rw [map_sub,one_mul] at hc
  have hg := (P x).le_of_opNorm_le (r.contract x hx.le) (G u : H)
  rw [one_mul,Submodule.norm_coe] at hg
  have hh := (r.high x hx.le u).trans (norm_sub_le _ _)
  rw [Submodule.norm_coe] at hh
  have hu : ‖w - P x w‖ < ε / 2 := by
    apply lt_of_mul_lt_mul_left _ hx.le
    have bh := (div_lt_iff₀ hε).mp hx'
    change x * ‖w - P x w‖ ≤ _ at hh
    linarith
  rw [dist_eq_norm]
  have h1 := norm_sub_le (P x v - P x w) (w - P x w)
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := norm_sub_le (P x v - w) (v - w)
  rw [sub_sub_sub_cancel_right] at h2
  linarith

def Compose.edge (x : ℝ) (j : ℕ) := 2^j * x

def Compose.slice (P : ℝ → Op H) (x : ℝ) (j : ℕ) :=
  P (edge x (j+1)) - P (edge x j)

private theorem ends {x : ℝ} (hx : 0 < x) (j : ℕ) :
    x ≤ edge x j ∧ edge x j ≤ edge x (j+1) := by
  unfold edge
  rw [pow_succ]
  exact ⟨le_mul_of_one_le_left hx.le (one_le_pow₀ (by norm_num)),
    mul_le_mul_of_nonneg_right (by linarith [pow_pos (by norm_num : (0:ℝ)<2) j]) hx.le⟩

omit [CompleteSpace H] in
theorem Compose.exhaust (r : EnergyCut G P) (dense : Dense (U : Set H)) {x : ℝ}
    (hx : 0 < x) (v : H) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, slice P x j v) atTop (𝓝 (v - P x v)) := by
  have h : Tendsto (edge x) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hx
  have hz := ((strong r dense v).comp h).sub_const (P x v)
  refine hz.congr fun n => ?_
  change P (edge x n) v - P x v = ∑ j ∈ Finset.range n, (P (edge x (j+1)) v - P (edge x j) v)
  rw [Finset.sum_range_sub (fun j => P (edge x j) v)]
  simp only [edge,pow_zero,one_mul]

omit [CompleteSpace H] in
/-- From polynomial growth and the small-energy bound, summed uniformly
for both fixed and moving cutoffs. The actual band ends are at 2^(j+1) x. -/
theorem Compose.growth {D : Index → ℝ → Op H} {M : ℝ} {m : ℕ}
    (poly : ∀ i x, 0 < x → ‖D i x‖ ≤ M * (1+x)^m)
    (small : magnitude D =o[𝓝[>] (0 : ℝ)] (fun x => x^5)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x e : ℝ, 0 < x → x ≤ e → e ≤ 1 → ∀ j : ℕ, ∀ i,
      ‖D i (edge x (j+1))‖ ≤ K * e^5 * (2^j)^(5+m) := by
  obtain ⟨C,w⟩ := D6.growth poly small.isBigO
  have hc := (w (0,0,0)).constant
  refine ⟨C * 3^(5+m), by positivity, ?_⟩
  intro x e hx hxe he j i
  have he' := hx.trans_le hxe
  let L := edge x (j+1) / e
  have hl : 0 < L := by unfold L edge; positivity
  have h := (w i).scaled (p := 5) (by norm_num) ((one_le_inv₀ he').mpr he) hl
  rw [div_inv_eq_mul, show L * e = edge x (j+1) from div_mul_cancel₀ _ he'.ne',
    show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast,inv_pow,
    show ‖(↑((e^5)⁻¹) : ℂ) • D i (edge x (j+1))‖ = ‖(↑((e^5)⁻¹) : ℂ)‖ * ‖D i (edge x (j+1))‖ from norm_smul (↑((e^5)⁻¹) : ℂ) (D i (edge x (j+1))),Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ (e^5)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < e^5)] at h
  have hL : L ≤ 2^j * 2 := by
    apply (div_le_iff₀ he').mpr
    rw [edge,pow_succ]
    exact mul_le_mul_of_nonneg_left hxe (by positivity)
  have hk : 1 + L ≤ 3 * 2^j := by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]
  refine h.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk (5+m)) hc)
      (by positivity : 0 ≤ e^5)).trans_eq ?_)
  rw [mul_pow]
  ring

#print axioms XuGap.Compose.strong
#print axioms XuGap.Compose.exhaust
#print axioms XuGap.Compose.growth

variable {HP : ℝ → Op H}

/-- The bounded compression is the action of the energy on a cut vector. -/
def Compose.Energy (r : EnergyCut G P) (HP : ℝ → Op H) : Prop :=
  ∀ d : ℝ, ∀ hd : 0 < d, ∀ v, HP d v = (G (r.core hd.le v) : H)

private theorem energy_mul {r : EnergyCut G P} (h : Energy r HP) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    HP b * P a = HP a ∧ P a * HP b = HP a := by
  have hb := ha.trans_le hab
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.mul_apply,h b hb,h a ha]
    exact congrArg (fun u : U => (G u : H)) (Subtype.ext (DFunLike.congr_fun (nested r ha hab) v))
  · apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.mul_apply,h b hb,h a ha,r.reduce a ha.le]
    exact congrArg (fun u : U => (G u : H)) (Subtype.ext (DFunLike.congr_fun (nested' r ha hab) v))

omit [CompleteSpace H] in
private theorem energy_bound {r : EnergyCut G P} (h : Energy r HP) {a : ℝ} (ha : 0 < a) :
    ‖HP a‖ ≤ a := by
  apply (HP a).opNorm_le_bound ha.le
  intro v
  rw [h a ha,Submodule.norm_coe]
  exact (r.low a ha.le _ (r.core_fixed ha.le v)).trans
    (mul_le_mul_of_nonneg_left (r.core_contract ha.le v) ha.le)

/-- The extension on the complement is necessary: a lower bound by a
positive energy on the entire space fails for an operator extended by zero. -/
theorem Compose.extend_generator {r : EnergyCut G P} (h : Energy r HP) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ A : Op H, A * (P b - P a) = (P b - P a) * HP b ∧ ∀ w, a * ‖w‖ ≤ ‖A w‖ := by
  let Q := P b - P a
  have hb := ha.trans_le hab
  have sa : ContinuousLinearMap.adjoint Q = Q := by
    rw [show Q = P b - P a from rfl,map_sub,cutAdj r hb,cutAdj r ha]
  have iq : Q * Q = Q := by
    have z : ContinuousLinearMap.adjoint Q * Q = Q := (orthogonal r ha hab).1
    rwa [sa] at z
  have cq : HP b * Q = Q * HP b := by
    unfold Q
    rw [mul_sub,sub_mul,(energy_mul h hb le_rfl).1,(energy_mul h hb le_rfl).2,
      (energy_mul h ha hab).1,(energy_mul h ha hab).2]
  refine ⟨HP b * Q + a • ((1 : Op H) - Q), ?_, ?_⟩
  · change (_ + _) * Q = Q * HP b
    rw [add_mul,mul_assoc,iq,smul_mul_assoc,sub_mul,one_mul,iq,sub_self,smul_zero,add_zero,cq]
  intro w
  have orth (u : H) : ⟪Q u, w - Q w⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right Q,sa,map_sub]
    change ⟪u,Q w - (Q * Q) w⟫_ℂ = 0
    rw [iq,sub_self,inner_zero_right]
  have lo : a * ‖Q w‖ ≤ ‖HP b (Q w)‖ := by
    have eq : P b * Q = Q := by unfold Q; rw [mul_sub,nested r hb le_rfl,nested r ha hab]
    have z : P a * Q = 0 := by unfold Q; rw [mul_sub,nested' r ha hab,nested r ha le_rfl,sub_self]
    have hz : P a * HP b * Q = 0 := by rw [mul_assoc,cq,← mul_assoc,z,zero_mul]
    have t := r.high a ha.le (r.core hb.le (Q w))
    rw [← h b hb] at t
    change a * ‖(P b * Q) w - P a ((P b * Q) w)‖ ≤ ‖HP b (Q w) - (P a * HP b * Q) w‖ at t
    rw [eq,show P a (Q w) = 0 from DFunLike.congr_fun z w,hz,ContinuousLinearMap.zero_apply,
      sub_zero,sub_zero] at t
    exact t
  have sc : ⟪HP b (Q w), a • (w - Q w)⟫_ℂ = 0 := by
    rw [show HP b (Q w) = Q (HP b w) from DFunLike.congr_fun cq w,← Complex.coe_smul a,inner_smul_right]
    rw [orth,mul_zero]
  have split := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (orth w)
  rw [add_sub_cancel] at split
  change a * ‖w‖ ≤ ‖HP b (Q w) + a • (w - Q w)‖
  apply le_of_sq_le_sq _ (norm_nonneg _)

  have add := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ sc
  simp only [← sq] at split add
  rw [add,norm_smul,Real.norm_of_nonneg ha.le,mul_pow,split,mul_add,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (by positivity) lo 2) (by rw [mul_pow])

omit [CompleteSpace H] in
private theorem normPair {A B : Op H} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
  (norm_mul_le A B).trans ((mul_le_mul hA hB (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

def Compose.timeLaw (tr : ℝ → Translations H) (HP : ℝ → Op H) : Prop :=
  ∀ b, 0 < b → ∀ R : ℝ, 0 < R → ∀ y : X,
    HasLineDerivAt ℝ (fun z : X => (tr b).L (R • z))
      ((Complex.I * (R:ℂ)) • (HP b * (tr b).L (R • y))) y (e 0) ∧
    HasLineDerivAt ℝ (fun z : X => (tr b).R (R • z))
      (-(Complex.I * (R:ℂ)) • ((tr b).R (R • y) * HP b)) y (e 0)

def Compose.entry (T : Translations H) (Q V W : Op H) (y : X) :=
  (Q * T.L y) * W * (T.R y * V)

variable {tr : ℝ → Translations H}

omit [CompleteSpace H] in
private theorem entry_cont (T : Translations H) (Q V W : Op H) :
    Continuous (entry T Q V W) :=
  ((continuous_const.mul T.diffL.continuous).mul continuous_const).mul
    (T.diffR.continuous.mul continuous_const)

omit [CompleteSpace H] in
private theorem entry_bound {T : Translations H} {Q V W : Op H}
    (hq : ‖Q‖ ≤ 1) (hv : ‖V‖ ≤ 1) (y : X) :
    ‖entry T Q V W y‖ ≤ ‖W‖ :=
  block_norm _ _ _ (normPair hq (T.normL y)) (normPair (T.normR y) hv)

/-- Both time factors use the same translations as the single-field
smear. Only the finite-cutoff time law is required. -/
theorem Compose.flow {r : EnergyCut G P} (h : Energy r HP) (law : timeLaw tr HP)
    {d a b R M t : ℝ} (hd : 0 < d) (hda : d ≤ a) (hab : a ≤ b) (hr : 0 < R)
    (ht : t ≤ a - d) {W : Op H} (hw : ‖W‖ ≤ M) :
    TranslatedBlock (e 0) R M t (fun y =>
      entry (tr b) (P b - P a) (P d) W (R • y)) := by
  have ha := hd.trans_le hda
  have hb := ha.trans_le hab
  have hq := contraction (orthogonal r ha hab).1
  obtain ⟨A,eq,lower⟩ := extend_generator h ha hab
  let L := fun y : X => (P b - P a) * (tr b).L (R • y)
  let F := fun y : X => (tr b).R (R • y) * P d
  have cont : Continuous (fun z : X => R • z) := continuous_const.smul continuous_id
  refine translated_compression (e 0) L F W A (HP d) hw
    (fun y => normPair hq ((tr b).normL _))
    (fun y => normPair ((tr b).normR _) (r.contract d hd.le))
    (continuous_const.mul ((tr b).diffL.continuous.comp cont))
    (((tr b).diffR.continuous.comp cont).mul continuous_const)
    ?_ ?_ lower (energy_bound h hd) ht
  · intro y
    have hz := (law b hb R hr y).1
    unfold HasLineDerivAt at hz ⊢
    simpa only [L,mul_smul_comm,← mul_assoc,eq] using hz.const_mul (P b - P a)
  · intro y
    have hz := (law b hb R hr y).2
    unfold HasLineDerivAt at hz ⊢
    simpa only [F,smul_mul_assoc,mul_assoc,(energy_mul h hd (hda.trans hab)).1,
      (energy_mul h hd le_rfl).2] using hz.mul_const (P d)

#print axioms XuGap.Compose.extend_generator
#print axioms XuGap.Compose.flow

variable {E : Type*} [Ring E] [Algebra ℝ E]
  {T : I → I → Read E} {J : I → Read E} {π : I → E} {c : ℝ}
  {D : Index → ℝ → Op H} {grad : I × Index → ℝ → Op H}
  {ex : ∀ d : ℝ, 0 < d → External E H}

/-- The ordinary (unprojected) local stress measurement, with strict
spacelike margin. No projected commutator is part of the data. -/
def Compose.ordinary (T : I → I → Read E) (J : I → Read E) (π : I → E) (A : E) (r : ℝ) :=
  0 < r ∧ ∃ ρ, 2*ρ < r ∧
    (∀ j k, Local ρ ((bracket A).comp (T j k))) ∧
    (∀ s, Local ρ ((bracket A).comp (J s))) ∧
    Measured (fun j k => (bracket A).comp (T j k)) (fun j => bracket A (π j)) r

private theorem localWord {A : E} {r : ℝ} (cons : Conserved T) (o : ordinary T J π A r) :
    Word T J π A r := by
  obtain ⟨hr,ρ,hρ,ht,hj,hm⟩ := o
  exact word_from_one hr hρ cons ht hj hm

def Compose.entries (tr : ℝ → Translations H) (D : Index → ℝ → Op H) (b : ℝ) (Q V : Op H)
    (i : Fin N) := entry (tr b) Q V (D (index i) b)

/-- One real distribution, tested in physical coordinates. Q only
postcomposes a bounded block. The test is arbitrary, not a charge. -/
def Compose.smears (tr : ℝ → Translations H) (P : ℝ → Op H)
    (D : Index → ℝ → Op H) (ex : ∀ d : ℝ, 0 < d → External E H)
    (T : I → I → Read E) (J : I → Read E) (c : ℝ) : Prop :=
  ∀ d, ∀ hd : 0 < d, ∀ b, d ≤ b → ∀ Q : Op H, Q * P b = Q → ∀ f, Compact f →
    physical f (entries tr D b Q (P d)) = Q * (ex d hd).right (field T J c f) ∧
    physical f (entries tr D b Q (P d)) = Q * (ex d hd).rightStar (field T J c f)

/-- A single mollified component at each scale, independent of the
test radius, transfer band, cutoff and translation direction. -/
def Compose.inserts (tr : ℝ → Translations H) (P : ℝ → Op H)
    (D : Index → ℝ → Op H) (ex : ∀ d : ℝ, 0 < d → External E H)
    (p : Mollifier) (obs : Index → ℕ → E) : Prop :=
  ∀ d, ∀ hd : 0 < d, ∀ b, d ≤ b → ∀ Q : Op H, Q * P b = Q → ∀ i n,
    p.test (entry (tr b) Q (P d) (D i b)) n = Q * (ex d hd).right (obs i n) ∧
    p.test (entry (tr b) Q (P d) (D i b)) n = Q * (ex d hd).rightStar (obs i n)

variable {p : Mollifier} {obs : Index → ℕ → E}

private def sample {d b R M t : ℝ} {Q : Op H} (r : EnergyCut G P) (hd : 0 < d)
    (hq : ContinuousLinearMap.adjoint Q * Q = Q) (hb : ∀ i, ‖D i b‖ ≤ M)
    (ht : 0 < t → ∀ i, TranslatedBlock (e 0) R M t
      (fun y => entries tr D b Q (P d) i (R • y))) : Samples H R M t where
  d := entries tr D b Q (P d)
  ds := entries tr D b Q (P d)
  continuous _ := entry_cont _ _ _ _
  continuousStar _ := entry_cont _ _ _ _
  bound i y := (entry_bound (contraction hq) (r.contract d hd.le) y).trans (hb (index i))
  boundStar i y := (entry_bound (contraction hq) (r.contract d hd.le) y).trans (hb (index i))
  flow := ht
  flowStar := ht

private theorem rep {d b R M t : ℝ} {Q : Op H} (r : EnergyCut G P) (hd : 0 < d)
    (hdb : d ≤ b) (hq : ContinuousLinearMap.adjoint Q * Q = Q) (hqb : Q * P b = Q)
    (hb : ∀ i, ‖D i b‖ ≤ M)
    (ht : 0 < t → ∀ i, TranslatedBlock (e 0) R M t
      (fun y => entries tr D b Q (P d) i (R • y)))
    (sm : smears tr P D ex T J c) (ins : inserts tr P D ex p obs) (i : Fin N) :
    Represents (sample r hd hq hb ht) Q (ex d hd) T J c p (obs (index i)) i :=
  ⟨hq,fun f hf => (sm d hd b hdb Q hqb f hf).1,fun f hf => (sm d hd b hdb Q hqb f hf).2,
    fun n => (ins d hd b hdb Q hqb (index i) n).1,fun n => (ins d hd b hdb Q hqb (index i) n).2⟩

private theorem sliced {r : EnergyCut G P} (h : Energy r HP) (law : timeLaw tr HP)
    {d x R M : ℝ} (hd : 0 < d) (hdx : d < x) (hr : 0 < R) (j : ℕ)
    (bound : ∀ i, ‖D i (edge x (j+1))‖ ≤ M) :
    0 < (x-d)*2^j → ∀ i, TranslatedBlock (e 0) R M ((x-d)*2^j)
      (fun y => entries tr D (edge x (j+1)) (slice P x j) (P d) i (R • y)) := by
  intro _ i
  obtain ⟨h₁,h₂⟩ := ends (hd.trans hdx) j
  apply flow h law hd (hdx.le.trans h₁) h₂ hr _ (bound (index i))
  unfold edge
  nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)) hd.le]

/-- Derive one Ward expansion. The only commutator input concerns
the *global* momentum and an ordinary local insertion. -/
theorem Compose.tested {r : EnergyCut G P} (h : Energy r HP) (dense : Dense (U : Set H))
    (law : timeLaw tr HP) (cons : Conserved T)
    (sm : smears tr P D ex T J c) (ins : inserts tr P D ex p obs)
    {d x R K : ℝ} {m : ℕ} (hd : 0 < d) (hdx : d < x) (hr : 2 < R) (hk : 0 ≤ K)
    (bound : ∀ j : ℕ, ∀ i, ‖D i (edge x (j+1))‖ ≤ K * (2^j)^m)
    (μ : I) (i : Fin N) (F : Op H)
    (loc : ∀ᶠ n in atTop, ordinary T J π (obs (index i) n) 1)
    (diff : ∀ᶠ n in atTop, p.test ((tr d).orbit F) n =
      Complex.I • (ex d hd).compress (π μ * obs (index i) n - obs (index i) n * π μ)) :
    SmearedWard cost m R (magnitude D x) K (x-d) F := by
  have hx := hd.trans hdx
  have hr' : 0 < R := by linarith
  have lp : ContinuousLinearMap.adjoint (P x) * P x = P x := by
    rw [cutAdj r hx,nested r hx le_rfl]
  have lv := rep (R := R) (t := 0) r hd hdx.le lp (nested r hx le_rfl)
    (fun i => le_magnitude D x i) (fun ht => (lt_irrefl _ ht).elim) sm ins i
  have hv (j : ℕ) := rep r hd (hdx.le.trans ((ends hx j).1.trans (ends hx j).2))
    (orthogonal r (hx.trans_le (ends hx j).1) (ends hx j).2).1
    (orthogonal r (hx.trans_le (ends hx j).1) (ends hx j).2).2
    (bound j) (sliced h law hd hdx hr' j (bound j)) sm ins i
  have hg := from_samples μ i c p (ex d hd) (obs (index i)) ((tr d).orbit F)
    cons (loc.mono fun _ ho => localWord cons ho) hr' (by linarith : 2*1 < R)
    (sub_pos.mpr hdx) hk ((tr d).differentiable F).continuous ((tr d).bound F)
    diff _ _ (P x) (slice P x) (exhaust r dense hx) lv hv
  rwa [(tr d).origin] at hg

#print axioms XuGap.Compose.tested

/-- Common-domain infinitesimal translation of the regularized field.
The generator π is independent of the hook profiles. -/
def Compose.infinitesimal (tr : ℝ → Translations H) (grad : I × Index → ℝ → Op H)
    (ex : ∀ d : ℝ, 0 < d → External E H) (π : I → E)
    (p : Mollifier) (obs : Index → ℕ → E) : Prop :=
  ∀ d, ∀ hd : 0 < d, ∀ μ i, ∀ᶠ n in atTop,
    p.test ((tr d).orbit (grad (μ,i) d)) n =
      Complex.I • (ex d hd).compress (π μ * obs i n - obs i n * π μ)

/-- Simultaneous all-direction E.2 input from ordinary local probes.
The global K and order are fixed before choosing e, l or n. -/
theorem Compose.shrinking {r : EnergyCut G P} (h : Energy r HP) (dense : Dense (U : Set H))
    (law : timeLaw tr HP) (cons : Conserved T)
    (sm : smears tr P D ex T J c) (ins : inserts tr P D ex p obs)
    (loc : ∀ i, ∀ᶠ n in atTop, ordinary T J π (obs i n) 1)
    (diff : infinitesimal tr grad ex π p obs)
    {m : ℕ} {M : ℝ} (poly : ∀ i x, 0 < x → ‖D i x‖ ≤ M * (1+x)^m)
    (small : magnitude D =o[𝓝[>] (0 : ℝ)] (fun x => x^5)) {e₀ : ℝ} (cap : e₀ ≤ 1) :
    SmearedFamily D grad e₀ := by
  obtain ⟨K,hK,hb⟩ := growth poly small
  refine ⟨cost,5+m,K,cost_nonneg,hK,?_⟩
  rintro e he he₀ l hl n ⟨μ,i⟩
  obtain ⟨i,rfl⟩ : ∃ j, index j = i := (Fintype.equivFin Index).symm.surjective i
  have hx : 0 < band e n := lt_of_lt_of_le (by positivity) (band_range he n).1
  have hd : 0 < band e (n+1) := lt_of_lt_of_le (by positivity) (band_range he _).1
  have hdx : band e (n+1) < band e n := by
    apply sub_pos.mp
    rw [band_gap]
    positivity
  have hr : 2 < radius e l n := by
    rw [radius,lt_div_iff₀ he]
    have q := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2 ≤ l + 2*n by omega)
    linarith
  exact tested h dense law cons sm ins hd hdx hr (by positivity)
    (hb _ _ hx (band_range he n).2 (he₀.trans cap)) μ i _ (loc _) (diff _ hd μ _)

def Compose.chargeRadius (n : ℕ) : ℝ := (n:ℝ) + 1
private theorem positive_length (n : ℕ) : 0 < chargeRadius n := by unfold chargeRadius; positivity
private theorem diverges : Tendsto chargeRadius atTop atTop :=
  tendsto_atTop_mono (fun n : ℕ => (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) : (n:ℝ) ≤ chargeRadius n)) tendsto_natCast_atTop_atTop

private theorem compact_charge (n : ℕ) : Compact (test (e 0) (chargeRadius n)) :=
  fun _ _ _ => (test_regular (positive_length n) (e 0) _ _ _).2

/-- One uniform fixed-transfer estimate, applied below to each order
of the same real field. The right column is not assumed to decay. -/
theorem Compose.fixed {r : EnergyCut G P} (h : Energy r HP) (dense : Dense (U : Set H))
    (law : timeLaw tr HP) {d x : ℝ} (hd : 0 < d) (hdx : d < x) (hx : x ≤ 1)
    {m : ℕ} {M : ℝ} (poly : ∀ i t, 0 < t → ‖D i t‖ ≤ M * (1+t)^m)
    (small : magnitude D =o[𝓝[>] (0 : ℝ)] (fun t => t^5))
    (L : ℕ → Op H)
    (read : ∀ n b, d ≤ b → ∀ Q : Op H, Q * P b = Q →
      physical (test (e 0) (chargeRadius n)) (entries tr D b Q (P d)) = Q * L n) :
    HighResolution (fun n => L n - (P x).comp (L n)) := by
  have hx' := hd.trans hdx
  obtain ⟨K,hK,hb⟩ := growth poly small
  refine ⟨cost,chargeRadius,K*x^5,x-d,5+m,cost_nonneg,by positivity,
    sub_pos.mpr hdx,diverges,Eventually.of_forall fun n => ?_⟩
  refine ⟨fun j => slice P x j * L n,?_,fun v => exhaust r dense hx' (L n v)⟩
  intro j
  obtain ⟨h₁,h₂⟩ := ends hx' j
  have o := orthogonal r (hx'.trans_le h₁) h₂
  have hj := hb x x hx' le_rfl hx j
  dsimp only [slice]
  rw [← read n _ (hdx.le.trans (h₁.trans h₂)) _ o.2,physical_eq_block (positive_length n)]
  apply chargeBlock
  · intro i y
    exact (entry_bound (contraction o.1) (r.contract d hd.le) _).trans (hj (index i))
  · exact sliced h law hd hdx (positive_length n) j hj

omit [CompleteSpace H] in
private theorem low_zero (r : EnergyCut G P) {d x : ℝ} (hd : 0 < d) (hdx : d < x)
    (zero : ∀ i, D i x = 0) (L : ℕ → Op H)
    (read : ∀ n b, d ≤ b → ∀ Q : Op H, Q * P b = Q →
      physical (test (e 0) (chargeRadius n)) (entries tr D b Q (P d)) = Q * L n) :
    ∀ n, (P x).comp (L n) = 0 := by
  intro n
  change P x * L n = 0
  rw [← read n _ hdx.le _ (nested r (hd.trans hdx) le_rfl)]
  simp [physical,entries,entry,zero]

/-- Full cyclic sector, no stress-tensor cyclicity assumption. Both
right-compressed legs are eliminated by the same dyadic slices. -/
theorem Compose.zero_energy {r : EnergyCut G P} (h : Energy r HP) (dense : Dense (U : Set H))
    (law : timeLaw tr HP) (cons : Conserved T) (sm : smears tr P D ex T J c)
    {m : ℕ} {M : ℝ} (poly : ∀ i t, 0 < t → ‖D i t‖ ≤ M * (1+t)^m)
    (small : magnitude D =o[𝓝[>] (0 : ℝ)] (fun t => t^5))
    {d x : ℝ} (hd : 0 < d) (hdx : d < x) (hx : x ≤ 1) (zero : ∀ i, D i x = 0)
    {α : Type*} (A : α → E) (Ω : H)
    (words : ∀ i, ∃ ρ, ordinary T J π (A i) ρ)
    (cyclic : Dense (↑(Submodule.span ℂ (range (fun i => (ex d hd).right (A i) Ω))) : Set H))
    (vac : (ex d hd).right (π 0) Ω = 0)
    (ham : ∀ i, (ex d hd).compress (π 0 * A i) Ω = HP d ((ex d hd).right (A i) Ω)) :
    HP d = 0 := by
  let L := fun n => charge T J c (chargeRadius n)
  have elim (B : ℕ → Op H) (read : ∀ n b, d ≤ b → ∀ Q : Op H, Q * P b = Q →
      physical (test (e 0) (chargeRadius n)) (entries tr D b Q (P d)) = Q * B n) :=
    recover_charge (P x) B (low_zero r hd hdx zero B read)
      (fixed_transfer (fixed h dense law hd hdx hx poly small B read))
  refine cyclic_ward Ω _ (fun i => (ex d hd).rightStar (A i)) (HP d)
    (fun n => (ex d hd).right (L n)) (fun n => (ex d hd).rightStar (L n)) cyclic ?_
    (elim _ fun n b hb Q hQ => (sm d hd b hb Q hQ _ (compact_charge n)).1)
    (elim _ fun n b hb Q hQ => (sm d hd b hb Q hQ _ (compact_charge n)).2)
  intro i v
  obtain ⟨ρ,ho⟩ := words i
  filter_upwards [diverges.eventually (eventually_gt_atTop (2*ρ))] with n hn
  exact vacuum_ward (ex d hd) Ω (HP d) cons (localWord cons ho) vac (ham i)
    (positive_length n) hn c v

#print axioms XuGap.Compose.shrinking
#print axioms XuGap.Compose.fixed
#print axioms XuGap.Compose.zero_energy

/-- Partial composition, starting with D.1 shells and the output of D.3.
No high-band estimates or Ward expansions are hypotheses. The same
energy gives compression, vacuum range and joint mass conclusions. -/
theorem Compose.gap {r : EnergyCut G P} (h : Energy r HP) (dense : Dense (U : Set H))
    (law : timeLaw tr HP) (cons : Conserved T)
    (sm : smears tr P D ex T J c) (ins : inserts tr P D ex p obs)
    (loc : ∀ i, ∀ᶠ n in atTop, ordinary T J π (obs i n) 1)
    (diff : infinitesimal tr grad ex π p obs)
    {m : ℕ} {M e₀ : ℝ} (he₀ : 0 < e₀)
    (poly : ∀ i t, 0 < t → ‖D i t‖ ≤ M * (1+t)^m)
    (restrict : ∀ i x y, 0 < x → x ≤ y → D i x = (P x).comp ((D i y).comp (P x)))
    (small : magnitude D =o[𝓝[>] (0 : ℝ)] (fun t => t^5))
    (shells : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, 0 < t → t ≤ e₀ → ∀ i,
      Nonempty (TensorBand (tr t) (D i t) (fun j => grad j t) t K))
    {α : Type*} (A : α → E) (Ω : H)
    (words : ∀ i, ∃ ρ, ordinary T J π (A i) ρ)
    (cyclic : ∀ d, ∀ hd : 0 < d,
      Dense (↑(Submodule.span ℂ (range (fun i => (ex d hd).right (A i) Ω))) : Set H))
    (vac : ∀ d, ∀ hd : 0 < d, (ex d hd).right (π 0) Ω = 0)
    (ham : ∀ d, ∀ hd : 0 < d, ∀ i,
      (ex d hd).compress (π 0 * A i) Ω = HP d ((ex d hd).right (A i) Ω))
    (fixes : ∀ d, 0 < d → P d Ω = Ω)
    (unique : ∀ d, 0 < d → ∀ v, HP d v = 0 → P d v ∈ Submodule.span ℂ ({Ω} : Set H))
    {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    (μ : H → Measure (ℝ × V))
    (spectral : ∀ d, 0 < d → ∀ v,
      (∫⁻ z in {z : ℝ × V | z.1 ≤ d}, ENNReal.ofReal z.1 ∂μ v) =
        ENNReal.ofReal (⟪v, HP d v⟫_ℂ).re)
    (future : ∀ z ∈ jointSupport μ, ‖z.2‖ ≤ z.1)
    (boost : ∀ z ∈ jointSupport μ, ∀ u : ℝ, 0 < u → ∃ q ∈ jointSupport μ,
      q.1 = (u * (z.1 - ‖z.2‖) + (z.1 + ‖z.2‖)/u)/2) :
    ∃ d : ℝ, 0 < d ∧ d ≤ e₀/4 ∧ (∀ i, D i (2*d) = 0) ∧ HP d = 0 ∧
      LinearMap.range (P d).toLinearMap = Submodule.span ℂ ({Ω} : Set H) ∧
      ∀ z ∈ jointSupport μ, z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2 := by
  have sf : ShellFamily D grad (min e₀ 1) := by
    obtain ⟨K,hK,hw⟩ := shells
    refine ⟨unitCut,K,hK,?_⟩
    intro t ht hb i
    obtain ⟨w⟩ := hw t ht (hb.trans (min_le_left _ _)) i
    exact ⟨TensorBand.control (grad := grad) w⟩
  have ward := shrinking h dense law cons sm ins loc diff poly small (min_le_right e₀ 1)
  have bands := D6.estimates r (lt_min he₀ one_pos) restrict small sf ward
  obtain ⟨y,hy,hy₀,hzero⟩ := bands.zero_compression
  have hd : 0 < y/4 := by positivity
  have hz := zero_energy h dense law cons sm poly small hd (by linarith : y/4 < y/2)
    (by linarith [hy₀.trans (min_le_right _ _)]) hzero A Ω words
    (cyclic _ hd) (vac _ hd) (ham _ hd)
  refine ⟨y/4,hd,by linarith [hy₀.trans (min_le_left _ _)],?_,hz,
    vacuum_range Ω _ _ (fixes _ hd) (unique _ hd) hz,
    sector_invariant_mass μ HP spectral future boost hd hz⟩
  rw [show 2*(y/4) = y/2 by ring]
  exact hzero

#print axioms XuGap.Compose.gap

end XuGap
