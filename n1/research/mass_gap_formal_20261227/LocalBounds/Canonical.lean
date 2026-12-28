import LocalBounds.Bridge

/-!
# Canonical current and momentum blocks for the D1 to D2 argument

Supplement to the review of Bridge.lean (30919920c082).
The only input to the fixed-band calculation is a D1.Smears witness.
Both parities and both charge orders are retained through the mollifier.
-/
noncomputable section
open Filter Topology MeasureTheory Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.D12.Canonical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {S : Superalgebra D} {cut : ℝ → D2.Op H}
  {r : EnergyCut (S.P 0) cut} {V τ : Type*} [AddCommGroup V] [Module ℂ V]
  {P : PointMultiplet S V τ} {T : D1.Vec → D1.Vec → V} {E : ℝ} {he : 0 ≤ E}

private def bracket (Q : D2.Op H) (p : Bool) : D2.Op H →L[ℂ] D2.Op H :=
  if p then D1.anti Q else
    ContinuousLinearMap.mul ℂ _ Q - (ContinuousLinearMap.mul ℂ _).flip Q

omit [CompleteSpace H] in
private theorem bracket_apply (Q A : D2.Op H) (p : Bool) :
    bracket Q p A = gradedAction Q p A := by cases p <;> rfl

private theorem move (U : Translations H) (f : LowPass) (a b : ℝ)
    (Q X : D2.Op H) (p : Bool) (hl : ∀ x, Commute Q (U.L x)) (hr : ∀ x, Commute Q (U.R x)) :
    D1.annulus U f a b (bracket Q p X) = bracket Q p (D1.annulus U f a b X) := by
  have h (s : ℝ) : D1.filterOp U f s (bracket Q p X) = bracket Q p (D1.filterOp U f s X) := by
    have hi : Integrable (fun x => f.f x • U.orbit X (s • x)) :=
      scaled_integrable (A := fun x => U.orbit X (s • x)) f.integrable
        ((U.differentiable X).continuous.comp (continuous_const.smul continuous_id))
        (fun _ => U.bound X _)
    change (∫ x, f.f x • U.orbit (bracket Q p X) (s • x)) =
      bracket Q p (∫ x, f.f x • U.orbit X (s • x))
    rw [← (bracket Q p).integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards with x
    rw [map_smul]
    cases p <;> simp only [Translations.orbit, bracket_apply, gradedAction_odd,
      gradedAction_even, mul_add, add_mul, mul_sub, sub_mul] <;>
      rw [← mul_assoc Q, ← mul_assoc Q, (hl _).eq, mul_assoc (U.L _) Q,
        ← mul_assoc _ X Q, mul_assoc _ Q (U.R _), (hr _).eq, ← mul_assoc _ (U.R _) Q]
  simp only [D1.annulus, LinearMap.sub_apply, h, map_sub]

variable (F : D1.Smears P r he T)
include F

private theorem intertwine (j : D1.S) (dot p : Bool) (v : V)
    (hv : ∀ f, P.smear f (!p) v = 0) (n : ℕ) :
    D1.block F ((if dot then P.bar j else P.Q j) v) n =
      descentPhase • bracket (D2.charge S r dot j E) p (D1.block F v n) := by
  have hq (x : H) : r.core he (S.cutQ r he j x) = S.Q j (r.core he x) :=
    Subtype.ext (S.preserve r he (r.core_fixed he x) j).1
  have hb (x : H) : r.core he (S.cutBar r he j x) = S.bar j (r.core he x) :=
    Subtype.ext (S.preserve r he (r.core_fixed he x) j).2
  have h (f : τ) :
      D1.tested P f ((if dot then P.bar j else P.Q j) v) =
      (if dot then S.dotted j p else S.undotted j p) (D1.tested P f v) := by
    cases dot <;> cases p <;> simp only [Bool.not_false, Bool.not_true] at hv <;>
      simp [D1.tested, P.hQ, P.hbar, hv f]
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, bracket_apply]
  have ha : ContinuousLinearMap.adjoint (S.cutBar r he j) = S.cutQ r he j := by
    rw [← S.cut_adjoint r he j, ContinuousLinearMap.adjoint_adjoint]
  cases dot <;> cases p <;>
    simp only [Bool.false_eq_true, if_false, if_true] at h <;>
    simp only [D2.charge, dif_pos he, Bool.false_eq_true, if_false, if_true,
      gradedAction_odd, gradedAction_even, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, inner_add_right,
      inner_sub_right] <;>
    first
    | rw [← ContinuousLinearMap.adjoint_inner_left (S.cutBar r he j)]
    | rw [← ContinuousLinearMap.adjoint_inner_left (S.cutQ r he j)]
  all_goals
    simp only [ha, S.cut_adjoint, D1.block, F.form, hq, hb, h, Bool.false_eq_true,
      if_true, if_false, S.dotted_form, S.undotted_form, sub_eq_add_neg]

private theorem commutes (dot : Bool) (j : D1.S) (x : Spacetime) :
    Commute (D2.charge S r dot j E) (F.trans.L x) ∧
    Commute (D2.charge S r dot j E) (F.trans.R x) := by
  cases dot
  · simpa only [D2.charge, dif_pos he, Bool.false_eq_true, if_false] using
      And.intro (F.left j x) (F.right j x)
  · have hl : star (F.trans.L x) = F.trans.R x := F.dual x
    have hr : star (F.trans.R x) = F.trans.L x := by rw [← hl, star_star]
    have hq : star (S.cutQ r he j) = S.cutBar r he j := S.cut_adjoint r he j
    have h := congrArg star (F.right j x).eq.symm
    have k := congrArg star (F.left j x).eq.symm
    simp only [star_mul, hr, hq, hl] at h k
    simp only [D2.charge, dif_pos he, if_true]
    exact ⟨h,k⟩

theorem filtered_action (d : Bool) (m : ℕ) (j : D1.S) (dot p : Bool) (v : V)
    (hv : ∀ f, P.smear f (!p) v = 0) :
    filtered (D1.from_smears F) d m ((if dot then P.bar j else P.Q j) v) =
      rotatedAction (D2.charge S r dot j E) p (filtered (D1.from_smears F) d m v) := by
  let Q := D2.charge S r dot j E
  have t := ((bracket Q p).continuous.tendsto (F.read v)).comp (D1.block_limit F v)
  have h : F.read ((if dot then P.bar j else P.Q j) v) =
      descentPhase • bracket Q p (F.read v) :=
    tendsto_nhds_unique ((D1.block_limit F _).congr'
      (Eventually.of_forall (intertwine F j dot p v hv))) (t.const_smul descentPhase)
  change bandFilter F.trans d E m (F.read _) = _
  rw [h, map_smul]
  unfold bandFilter
  rw [move _ _ _ _ _ _ _ (fun x => (commutes F dot j x).1)
    (fun x => (commutes F dot j x).2), bracket_apply]
  rfl

omit F in
/-- This momentum is independent of the field, the test and the annulus. -/
def mom (S : Superalgebra D) (r : EnergyCut (S.P 0) cut) (E : ℝ) (a : D1.Vec) : D2.Op H :=
  let q := D2.charge S r false a.1 E
  let b := D2.charge S r true a.2 E
  (1/2 : ℂ) • (q * b + b * q)

omit F [CompleteSpace H] in
theorem physical_momentum (S : Superalgebra D) (r : EnergyCut (S.P 0) cut)
    (he : 0 ≤ E) (a : D1.Vec) (x : H) :
    mom S r E a x = (bispinor S.P a.1 a.2 (r.core he x) : H) := by
  simp only [mom, D2.charge, dif_pos he, if_true, Bool.false_eq_true, if_false,
    ContinuousLinearMap.smul_apply, S.cut_mixed, smul_smul]
  norm_num

theorem filtered_derivative (d : Bool) (m : ℕ) (a j : D1.S) (v : V)
    (hv : ∀ f, P.smear f true v = 0) :
    filtered (D1.from_smears F) d m (P.deriv a j v) =
      Complex.I • gradedAction (mom S r E (a,j)) false (filtered (D1.from_smears F) d m v) := by
  have hq : ∀ f, P.smear f false (P.Q a v) = 0 := fun f => by simp [P.hQ, hv f]
  have hb : ∀ f, P.smear f false (P.bar j v) = 0 := fun f => by simp [P.hbar, hv f]
  have g := congrArg (filtered (D1.from_smears F) d m) (P.mixed a j v)
  have h₁ := filtered_action F d m j true true (P.Q a v) hq
  have h₂ := filtered_action F d m a false true (P.bar j v) hb
  have h₃ := filtered_action F d m a false false v hv
  have h₄ := filtered_action F d m j true false v hv
  simp only [if_true, Bool.false_eq_true, if_false] at h₁ h₂ h₃ h₄
  have pair := rotatedAction_pair (D2.charge S r false a E) (D2.charge S r true j E)
    (filtered (D1.from_smears F) d m v) false
  simp only [Bool.not_false] at pair
  rw [map_add, map_smul, h₁, h₂, h₃, h₄, add_comm, pair] at g
  rw [mom, gradedAction_scalar, smul_comm Complex.I]
  change _ = (1/2 : ℂ) • translationAction _ _
  rw [g, smul_smul]
  norm_num

#print axioms XuGap.D12.Canonical.filtered_action
#print axioms XuGap.D12.Canonical.physical_momentum
#print axioms XuGap.D12.Canonical.filtered_derivative

omit F

/-- Pair a complex Cartesian test with the inverse Pauli components. -/
def applyDir {W : Type*} [AddCommGroup W] [Module ℂ W] (f : D1.Vec → W) (v : D2.Dir) :=
  ∑ i, ((v.1 i : ℂ) + Complex.I * v.2 i) • D1.cart f i

theorem apply_row {W : Type*} [AddCommGroup W] [Module ℂ W] (f : D1.Vec → W)
    (z : D1.Z) (a : D1.S) :
    applyDir f (row z a) = D1.mix z (fun j => f (a,j)) := by
  let L : (Fin 4 → ℂ) →ₗ[ℂ] W :=
    { toFun := fun v => ∑ i, v i • D1.cart f i
      map_add' := fun v w => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, smul_eq_mul] }
  let b := fun j i : Fin 4 => if j = i then (1 : ℂ) else 0
  have h (j : Fin 4) : L (b j) = D1.cart f j := by
    change (∑ i, (if j = i then (1 : ℂ) else 0) • D1.cart f i) = _
    simp
  have hs (u : D1.Vec) : L (D1.spin b u) = f u := by
    rw [← D1.spin_cart f u]
    unfold D1.spin
    split_ifs <;> simp only [map_add, map_sub, map_smul, h]
  have e : (fun i => ((row z a).1 i : ℂ) + Complex.I * (row z a).2 i) =
      D1.mix z (fun j => D1.spin b (a,j)) := by
    funext i
    simp only [row, mul_comm Complex.I, Complex.re_add_im]
    rcases (show ∀ a : D1.S, a = 0 ∨ a = 1 by decide) a with rfl | rfl <;>
      simp [D1.mix, D1.spin, b, mul_add, mul_ite]
  change L (fun i => ((row z a).1 i : ℂ) + Complex.I * (row z a).2 i) = _
  rw [e]
  simp only [D1.mix, map_add, map_smul, hs]

def family (P : PointMultiplet S V τ) (r : EnergyCut (S.P 0) cut)
    (read : ℝ → V →ₗ[ℂ] D2.Op H) (U : ℝ → Translations H) : Blocks H :=
  fun d m e =>
    { M := applyDir (mom S r e)
      U := applyDir (fun a => bandFilter (U e) d e m (read e (D1.J P a))) }

theorem laws (F : D1.Smears P r he T)
    (read : ℝ → V →ₗ[ℂ] D2.Op H) (U : ℝ → Translations H)
    (hr : F.read = read E) (hu : F.trans = U E) :
    Laws (D1.from_smears F) (family P r read U) := by
  constructor
  · intro d m n a
    simp only [family, apply_row, ← hr, ← hu, D1.J, D1.jz, D1.mix, map_add, map_smul]
    rfl
  · intro d m n a b
    have hv : ∀ f, P.smear f true (D1.jz P (spinor n) b) = 0 := by
      intro f
      simp [D1.jz, D1.mix, P.hJ]
    simp only [family, apply_row, D1.pz, D1.mix, LinearMap.add_apply,
      LinearMap.smul_apply, map_add, map_smul, filtered_derivative F d m a _ _ hv,
      gradedAction_even, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  · intro d m j v hv
    exact filtered_action F d m j true false v hv

#print axioms XuGap.D12.Canonical.apply_row
#print axioms XuGap.D12.Canonical.laws

private theorem direction_star (f g : D1.Vec → D2.Op H)
    (h : ∀ a, star (f a) = g a.swap) (v : D2.Dir) :
    star (applyDir f (D2.reflectDir v)) = applyDir g v := by
  have hcart (i : Fin 4) : star (D1.cart f i) = D1.cart g i := by
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
      rfl | rfl | rfl | rfl <;>
      simp [D1.cart, h, star_smul, add_comm]
    module
  simp [applyDir, D2.reflectDir, star_smul, hcart]

/-- For a real current, adjoint after the reverse test gives the forward
block on every complex direction. This is stronger than a norm identity. -/
theorem reverse_eq (F : D1.Smears P r he T)
    (read : ℝ → V →ₗ[ℂ] D2.Op H) (U : ℝ → Translations H)
    (hr : F.read = read E) (hu : F.trans = U E) (m : ℕ) :
    (family P r read U false m E).reverse = family P r read U true m E := by
  have hm (a : D1.Vec) : star (mom S r E a) = mom S r E a.swap := by
    simp [mom, star_smul, star_mul, D2.charge_star]
  have hj (a : D1.Vec) :
      star (bandFilter (U E) false E m (read E (D1.J P a))) =
        bandFilter (U E) true E m (read E (D1.J P a.swap)) := by
    have h : ContinuousLinearMap.adjoint (F.read (D1.J P a)) = F.read (D1.J P a.swap) :=
      (D1.from_smears F).current a
    rw [← hr, ← hu, ← h]
    exact (D1.reversed F.trans F.dual unitCut (shellRadius E m) (shellRadius E (m+1))
      (F.read (D1.J P a))).symm
  unfold D2.Block.reverse family
  congr 1
  · funext v
    exact direction_star _ _ hm v
  · funext v
    exact direction_star _ _ hj v

theorem common_block (F : D1.Smears P r he T)
    (read : ℝ → V →ₗ[ℂ] D2.Op H) (U : ℝ → Translations H)
    (hr : F.read = read E) (hu : F.trans = U E) (a : Slot) (m : ℕ) :
    blocks (family P r read U) a m E = family P r read U true m E := by
  unfold blocks
  split
  · rfl
  · exact reverse_eq F read U hr hu m

#print axioms XuGap.D12.Canonical.reverse_eq
#print axioms XuGap.D12.Canonical.common_block

/-- D1's normalized odd field. The reverse test precedes the adjoint. -/
def oddTest (P : PointMultiplet S V τ) (read : ℝ → V →ₗ[ℂ] D2.Op H)
    (U : ℝ → Translations H) (d : Bool) (n : Fin 4) (m : ℕ) (E : ℝ) :=
  let Y := bandFilter (U E) d E m (read E (D1.descended P (spinor n)))
  if d then Y else star Y

def restoreFactor (c : ℂ) (d : Bool) : ℂ :=
  let a := (Complex.I * descentPhase)⁻¹ * (-2 * c)
  if d then a else star a

theorem restore_odd (F : D1.Smears P r he T)
    (read : ℝ → V →ₗ[ℂ] D2.Op H) (U : ℝ → Translations H)
    (hr : F.read = read E) (hu : F.trans = U E) (j : Slot) (m : ℕ) :
    (channel j).odd S r E (blocks (family P r read U) j m E) =
      restoreFactor P.cX j.1 • oddTest P read U j.1 j.2.2 m E := by
  have hx : P.cX ≠ 0 := by rw [← P.common (F.test 0)]; exact (P.fz _).nonzero
  have hp : Complex.I * descentPhase ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  obtain ⟨d,b,n⟩ := j
  have h := oddLink_of_laws _ _ (laws F read U hr hu) d m b n
  change bandFilter F.trans d E m (F.read (D1.curl P (spinor n))) = _ at h
  rw [hr, hu, D1.restore P hx, map_smul, map_smul] at h
  have k := congrArg (fun Y => (Complex.I * descentPhase)⁻¹ • Y) h
  dsimp only at k
  rw [inv_smul_smul₀ hp, smul_smul] at k
  cases d
  · simpa only [channel, blocks, restoreFactor, oddTest, Bool.false_eq_true,
      if_false, star_smul, D2.Channel.odd_star] using (congrArg star k.symm)
  · exact k.symm

#print axioms XuGap.D12.Canonical.restore_odd

variable {X G W : Type*} [MeasurableSpace X] [Group G] [MeasurableSpace G]
  [MulAction G X] [MeasurableSMul₂ G X] [MeasurableMul G]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {μ : Measure X} [SigmaFinite μ] {R : G → D2.V ≃L[ℝ] D2.V}
  {J : X → D2.V →L[ℝ] W} {freq : X → D2.V →ₗ[ℝ] ℝ}
  {Ω : D} {s : D2.Split H} {k C : ℝ}

omit [CompleteSpace H] in
private theorem zero_real (P : PointMultiplet S V τ) (f : τ) :
    CoreAdjoint (D1.tested P f 0) (D1.tested P f 0) := by
  simp [CoreAdjoint, D1.tested]

/-- Comparing two energies needs a common sequence of real tests.
The mollifier records need not be definitionally identical. -/
theorem restrict_read {e : ℝ} {h : 0 ≤ e} (F : D1.RealSmears P r he)
    (G : D1.RealSmears P r h) (hle : E ≤ e) (same : F.test = G.test) (v : V) :
    F.read v = cut E * G.read v * cut E := by
  have core (x : H) : r.core h (cut E x) = r.core he x := by
    apply Subtype.ext
    change cut e (r.core he x) = (r.core he x : H)
    apply r.of_powers h ‖r.core he x‖
    intro n
    exact (r.low_powers he (r.core_fixed he x) n).2.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he hle n) (norm_nonneg _))
  let A := D1.generated F 0 1 (fun n => zero_real P (F.test n))
  let B := D1.generated G 0 1 (fun n => zero_real P (G.test n))
  have eq (n : ℕ) : D1.block A v n = cut E * D1.block B v n * cut E := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ← r.hermitian E he]
    unfold D1.block
    rw [A.form, B.form, core, core]
    change ⟪r.core he x, D1.tested P (F.test n) v (r.core he y)⟫_ℂ =
      ⟪r.core he x, D1.tested P (G.test n) v (r.core he y)⟫_ℂ
    rw [same]
  exact tendsto_nhds_unique ((D1.block_limit A v).congr' (Eventually.of_forall eq))
    (((D1.block_limit B v).const_mul (cut E)).mul_const (cut E))

/-- One translation intertwiner suffices, since the right one is its adjoint. -/
theorem restrict_orbit {e : ℝ} {h : 0 ≤ e} (F : D1.RealSmears P r he)
    (G : D1.RealSmears P r h) (hle : E ≤ e) (same : F.test = G.test)
    (x : Spacetime) (left : cut E * G.trans.L x = F.trans.L x * cut E) (v : V) :
    F.trans.orbit (F.read v) x = cut E * G.trans.orbit (G.read v) x * cut E := by
  have hp : star (cut E) = cut E := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro z
    change ⟪z, ContinuousLinearMap.adjoint (cut E) y⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, r.hermitian E he]
  have hf : star (F.trans.L x) = F.trans.R x := F.dual x
  have hg : star (G.trans.L x) = G.trans.R x := G.dual x
  have right := congrArg star left
  simp only [star_mul, hf, hg, hp] at right
  rw [Translations.orbit, Translations.orbit, restrict_read F G hle same v,
      ← mul_assoc (cut E) _ (G.trans.R x), ← mul_assoc (cut E) (G.trans.L x), left]
  simp only [mul_assoc, right]

#print axioms XuGap.D12.Canonical.restrict_read
#print axioms XuGap.D12.Canonical.restrict_orbit

/-- Conditional vacuum theorem with no free blocks, last variation,
reconstruction or tensor shell premise. The two odd estimates are in
the normalization of D1.descended. Each shell has a single Read. -/
theorem vacuum (P : PointMultiplet S V τ) (r : EnergyCut (S.P 0) cut)
    (χ : V) (read : ℝ → V →ₗ[ℂ] D2.Op H)
    (U : ℝ → Translations H) (o : Bool) (hk : k ≠ 0) (hc : 0 ≤ C)
    (shared : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∃ he : 0 ≤ E, ∃ F : D1.RealSmears P r he,
      F.trans = U E ∧ F.read = read E)
    (shell : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ d m z, D1.sampled z →
      ‖bandFilter (U E) d E m (read E (D1.descended P z))‖ ≤
        D1.oddSize C E (E / 2^(2*m)))
    (ν : Measure G) [SFinite ν] [NeZero ν] [ν.IsMulRightInvariant]
    (cov : D2.Covariant μ R J) (frame : ∀ p, D2.NullFrame R p (freq p))
    (sector : D2.Sector S r Ω s)
    (resolution : ∀ᶠ E in 𝓝[>] (0 : ℝ), Nonempty (D2.Resolution (U E) E))
    (joint : ∀ E, 0 < E → Commute s.N (cut E) ∧ Commute s.O (cut E))
    (spectral : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ m,
      Nonempty (D2.Read μ freq J s Ω (family P r read U true m E)))
    (timelike : ∀ d n m, (fun E => s.T (oddTest P read U d n m E Ω))
      =o[𝓝[>] (0 : ℝ)] (fun E => E^4 * Real.sqrt E)) :
    let A := D1.values P (D1.fzTensor P k χ) read o k
    (∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i x, (U E).orbit (A i E) x =
      cut E * (U (4*E)).orbit (A i (4*E)) x * cut E) →
    (∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ i, s.O (A i E Ω) = 0 ∧ s.N (A i E Ω) = 0) ∧
    (∀ i, (fun E => A i E Ω) =o[𝓝[>] (0 : ℝ)] (fun E => E^5)) ∧
    magnitude A =O[𝓝[>] (0 : ℝ)] (fun E => E^5) := by
  have eq : D1.values P (D1.fzTensor P k χ) read o k =
      D1.values P (D1.fzTensor P k 0) read o k := by
    funext i e
    unfold D1.values
    rw [D1.trace_independent]
  simp only [eq]
  intro nested
  let A := D1.values P (D1.fzTensor P k 0) read o k
  let u := family P r read U
  have smears : ∀ᶠ E in 𝓝[>] (0 : ℝ), ∃ he : 0 ≤ E,
      ∃ F : D1.Smears P r he (D1.fzTensor P k 0), F.trans = U E ∧ F.read = read E := by
    filter_upwards [shared] with e h
    obtain ⟨he,F,hU,hr⟩ := h
    exact ⟨he,D1.generated F 0 k (fun n => zero_real P (F.test n)),hU,hr⟩
  have pair := inputs P r (D1.fzTensor P k 0) read U u o hk (D1.fz_stress P hk 0) hc (by
    filter_upwards [smears,shell] with e h hs
    obtain ⟨he,F,hU,hr⟩ := h
    refine ⟨he,F,hr,hU,?_,laws F read U hr hU⟩
    rw [← hr, ← hU] at hs
    intro m
    exact ⟨hs true m,hs false m⟩)
  refine D2.real_tensor ν cov frame sector A (D1.gradients P (D1.fzTensor P k 0) read o k)
    U channel (weights k) (blocks u) resolution nested joint ?_ ?_ pair.1 pair.2
  · filter_upwards [smears,spectral] with e h hs
    obtain ⟨he,F,hU,hr⟩ := h
    intro j m
    unfold u
    rw [common_block F read U hr hU j m]
    exact hs m
  · intro j m
    refine ((timelike j.1 j.2.2 m).const_smul_left (restoreFactor P.cX j.1)).congr' ?_ .rfl
    filter_upwards [smears] with e h
    obtain ⟨he,F,hU,hr⟩ := h
    dsimp only [u]
    rw [restore_odd F read U hr hU j m, ContinuousLinearMap.smul_apply, map_smul, Pi.smul_apply]

#print axioms XuGap.D12.Canonical.vacuum
end XuGap.D12.Canonical
