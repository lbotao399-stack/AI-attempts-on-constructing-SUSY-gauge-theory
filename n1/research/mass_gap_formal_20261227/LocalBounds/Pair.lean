import LocalBounds.Joint
import LocalBounds.Gradient
import LocalBounds.Bridge

/-!
# The two timelike vacuum columns in Appendix D.1

Taking the adjoint of an operator reverses the scalar action. Placing
the second vector in the normed dual reverses it back. Both columns
can thus be tested by C.3 on the same finite family, before the last
charge. Neither column estimate is inferred from the other.
-/
noncomputable section
open Filter Topology MeasureTheory Asymptotics Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient
namespace Compose
end Compose
open Compose

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4000

local notation "lo" => 𝓝[>] (0:ℝ)
variable {H V W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {U : Submodule ℂ H} {A : Superalgebra U} {τ : Type*} {P : ℝ → Op H}
    {r : EnergyCut (A.P 0) P} {M : PointMultiplet A V τ}
    {tr : ℝ → Translations H} {read : ℝ → V →ₗ[ℂ] Op H}

abbrev Compose.Two (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H × NormedSpace.Dual ℂ H

def Compose.pair (T : Op H) (v : H) : Op H →L[ℂ] Two H where
  toFun X := (T (X v), InnerProductSpace.toDual ℂ H (T ((star X) v)))
  map_add' X Y := by
    simp only [star_add,ContinuousLinearMap.add_apply,map_add,Prod.mk_add_mk]
  map_smul' c X := by
    simp only [star_smul,ContinuousLinearMap.smul_apply,map_smul,map_smulₛₗ,
      RingHom.id_apply,starRingEnd_apply,star_star,Prod.smul_mk]
  cont := by
    have h := (ContinuousLinearMap.apply ℂ H v).continuous
    exact (T.continuous.comp h).prodMk
      ((InnerProductSpace.toDual ℂ H).continuous.comp (T.continuous.comp (h.comp continuous_star)))

def Compose.post {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (L : Op H →L[ℂ] K) (F : Orbit V (Op H)) : Orbit V K where
  tr t :=
    { toFun := fun v x => L (F.tr t v x)
      map_add' := fun v w => by ext x; simp only [map_add,Pi.add_apply]
      map_smul' := fun c v => by ext x; simp only [map_smul,Pi.smul_apply,RingHom.id_apply] }
  cont t v := L.continuous.comp (F.cont t v)
  bounded t v := by
    obtain ⟨C,hC⟩ := F.bounded t v
    exact ⟨‖L‖ * C, fun x => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))⟩

theorem Compose.post_covariant {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (L : Op H →L[ℂ] K) {F : Orbit V (Op H)} (cov : Covariant M F) :
    Covariant M (post L F) := by
  intro t i v x
  have h := cov t i v x
  unfold HasLineDerivAt at h ⊢
  exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) h

theorem Compose.post_delta {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]
    (L : Op H →L[ℂ] K) (F : Orbit V (Op H)) (p : LowPass) (z : V) (e t : ℝ) :
    delta (post L F) p z e t = L (delta F p z e t) := by
  obtain ⟨C,hC⟩ := F.bounded e z
  have move (a : ℝ) : p.cut ((post L F).tr e z) a = L (p.cut (F.tr e z) a) := by
    have h := scaled_integrable (A := fun x => F.tr e z (a • x)) p.integrable
      ((F.cont e z).comp (continuous_const.smul continuous_id)) (fun _ => hC _)
    rw [LowPass.cut,LowPass.cut,← L.integral_comp_comm h]
    simp only [map_smul]
    rfl
  rw [delta,delta,move,move,map_sub]

private theorem hand {T : Op H} {Ω : H} {X : ℝ → Op H}
    (small : (fun t => pair T Ω (X t)) =o[lo] (fun t => t^4 * Real.sqrt t)) :
    (fun t => T (X t Ω)) =o[lo] (fun t => t^4 * Real.sqrt t) ∧
    (fun t => T (star (X t) Ω)) =o[lo] (fun t => t^4 * Real.sqrt t) := by
  constructor
  · refine (isBigO_of_le lo ?_).trans_isLittleO small
    exact fun t => le_max_left _ _
  · refine (isBigO_of_le lo ?_).trans_isLittleO small
    intro t
    change _ ≤ max _ ‖InnerProductSpace.toDual ℂ H (T (star (X t) Ω))‖
    rw [LinearIsometryEquiv.norm_map]
    exact le_max_right _ _

private theorem spin_sample (n : Fin 4) : sampled (D12.spinor n) := by
  unfold sampled D12.spinor
  split_ifs <;> simp [north,south,D1.north,D1.south,D1.plus,D1.minus]

private theorem scaled_filters {e : ℝ} (he : 0 < e) (d : Bool) (m : ℕ)
    (v : V) :
    delta (blocks tr (positive read)) unitCut v e (e * (1 / 2^(2*m))) =
      D12.bandFilter (tr e) d e m (read e v) := by
  have a : 1 / (e * (1 / 2^(2*m))) = shellRadius e m := by
    rw [← mul_div_assoc,mul_one,div_div_eq_mul_div,one_mul,shellRadius]
  have b : 4 / (e * (1 / 2^(2*m))) = shellRadius e (m+1) := by
    rw [← mul_div_assoc,mul_one,div_div_eq_mul_div,shellRadius,Nat.mul_add,Nat.mul_one,pow_add]
    ring
  have cut : D12.testCut d = unitCut := by
    cases d
    · exact reverse_eq
    · rfl
  rw [delta,a,b,D12.bandFilter,cut]
  change D1.annulus (tr e) unitCut (shellRadius e m) (shellRadius e (m+1))
    (positive read e v) = _
  rw [positive,if_pos he]

private theorem restore_odd {e : ℝ} {ht : 0 ≤ e} {stress : D1.Vec → D1.Vec → V}
    (hx : M.cX ≠ 0) (B : D1.Band M r ht stress) (u : D12.Blocks H)
    (link : D12.OddLink B u) (d : Bool) (m : ℕ) (b : D1.S) (n : Fin 4) :
    (D12.direct b n).odd A r e (u d m e) =
      ((Complex.I * descentPhase)⁻¹ * (-2*M.cX)) •
        D12.bandFilter B.trans d e m (B.read (descended M (D12.spinor n))) := by
  have h := link d m b n
  rw [D1.restore M hx,map_smul,map_smul] at h
  have ph : descentPhase ≠ 0 := by
    intro he
    exact Complex.I_ne_zero (by rw [← descentPhase_sq,he,mul_zero])
  rw [mul_smul,show descended M (D12.spinor n) = D1.descended M (D12.spinor n) from rfl,
    h,inv_smul_smul₀ (mul_ne_zero Complex.I_ne_zero ph)]

/-- Only C6 strict displacement remainders on finitely many tests.
The same strict estimate is never transferred from a column to its adjoint. -/
theorem Compose.timelike (M : PointMultiplet A V τ) (r : EnergyCut (A.P 0) P)
    (tr : ℝ → Translations H) (read : ℝ → V →ₗ[ℂ] Op H) (χ : V) (κ : ℝ)
    (u : D12.Blocks H) (T : Op H) (Ω : H)
    (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M r ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (F t ht).trans = tr t ∧ (F t ht).read = read t)
    (hχ : ∀ t, ∀ ht : 0 < t, ∀ n,
      CoreAdjoint (D1.tested M ((F t ht).test n) χ) (D1.tested M ((F t ht).test n) χ))
    (laws : ∀ᶠ t in lo, ∀ ht : 0 < t,
      D12.Laws (D1.from_smears (D1.generated (F t ht) χ κ (hχ t ht))) u) :
    ∃ L : Finset Chart, Covered L ∧ ∃ tests : Finset (Probe L),
      ∀ (Z₀ : Orbit W (Two H)) (v : ℂ) (Y : Momentum → ℝ → ℝ → Z →ₗ[ℂ] W),
      v ≠ 0 → (∀ p ∈ tests, StrictDisplacement M
        (post (pair T Ω) (blocks tr (positive read))) Z₀ v Y p) →
      ∀ j m, (fun t => T ((D12.channel j).odd A r t (D12.blocks u j m t) Ω))
        =o[lo] (fun t => t^4 * Real.sqrt t) := by
  obtain ⟨L,hL,tests,go⟩ := displacement_to_timelike (S := A) (V := V) (τ := τ) (E := W) (Two H)
  refine ⟨L,hL,tests,?_⟩
  intro Z₀ v Y hv hg
  have hx : M.cX ≠ 0 := by
    rw [← M.common ((F 1 one_pos).test 0)]
    exact (M.fz _).nonzero
  have cov := Compose.covariance (M := M) (r := r) (tr := tr) (read := read)
    (fun t ht => ⟨F t ht,same t ht⟩)
  have strict := go M _ Z₀ v Y hv (post_covariant (pair T Ω) cov) hg
  rintro ⟨d,b,n⟩ m
  have hm : 1 / (2:ℝ)^(2*m) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,one_div_le_one_div_of_le one_pos (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)⟩
  have h := (strict (D12.spinor n) (spin_sample n) _ hm).const_smul_left
    ((Complex.I * descentPhase)⁻¹ * (-2*M.cX))
  have hp : (fun t => pair T Ω ((D12.direct b n).odd A r t (u d m t))) =o[lo]
      (fun t => t^4 * Real.sqrt t) := by
    refine h.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin,laws] with t (ht : 0 < t) hw
    let B := D1.from_smears (D1.generated (F t ht) χ κ (hχ t ht))
    have g := restore_odd hx B u (D12.oddLink_of_laws _ u (hw ht)) d m b n
    change _ = _ • D12.bandFilter (F t ht).trans d t m ((F t ht).read _) at g
    rw [(same t ht).1,(same t ht).2] at g
    rw [Pi.smul_apply,post_delta,scaled_filters ht d,g,map_smul]
  have h' := hand (T := T) (Ω := Ω)
    (X := fun t => (D12.direct b n).odd A r t (u d m t)) hp
  cases d
  · simp only [D2.Channel.odd_star] at h'
    exact h'.2
  · exact h'.1

#print axioms XuGap.Compose.post_covariant
#print axioms XuGap.Compose.post_delta
#print axioms XuGap.Compose.timelike
end XuGap
