import ChargeLimit.SwitchDiv
import ChargeLimit.SwitchVariation
import ChargeLimit.Pull

/-! The two scalar fields at spinor index zero suffice. Rotation
acts on the *stable* commutator, so it need not preserve a regulator. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Physical
open Frames Pauli
variable {T : QuantumTheory} {z y w : ℂ} {c : conserved T z y}

lemma transported_switch (V : Kinematics T) (c : conserved T z y) (n : ℕ) :
    transported V c 0 Pauli.swap 1 n = pull V 0 Pauli.swap (source c 0 n) := by
  rw [transported,swap_inv]
  simp [Fin.sum_univ_two]

lemma pull_single (V : Kinematics T) (A : Spin) (J : Op T) (b : Bool) (f : Test) :
    δ (pull V 0 A J) (T.field (.bilinear b) (tilt 0 A f)) 1 =
      pull V 0 A (δ J (T.field (.bilinear b) f) 1) := by
  rw [← pull_scalar V A b,δ,δ,pull_mul,pull_mul,one_smul,one_smul]
  simp only [pull,mul_sub,sub_mul]

def ActsOnScalar (c : conserved T z y) (w : ℂ) (α : Fin 2) : Prop :=
  ∀ (b : Bool) (f : Test), HasCompactSupport (⇑f) →
    ∀ᶠ n in atTop, δ (source c α n) (T.field (.bilinear b) f) 1 = varied T w α b f

theorem ActsOnScalar.rotate (V : Kinematics T) (h : ActsOnScalar c w 0) :
    ActsOnScalar c w 1 := by
  intro b f hf
  let g := CoreDomain.push 0 Pauli.swap f
  have he : tilt 0 Pauli.swap g = f := tilt_push _ _
  filter_upwards [spin_law V c 0 Pauli.swap 1 (.bilinear b) f hf,
    h b g (CompactVectors.push_compact _ _ hf)] with n hn hg
  change δ (source c 1 n) (T.field (.bilinear b) f) 1 =
    δ (transported V c 0 Pauli.swap 1 n) (T.field (.bilinear b) f) 1 at hn
  rw [hn,transported_switch,← he,pull_single,hg]
  exact pull_varied (α:=0) (β:=1) V swap_upper w b g

namespace TestFamily
variable (B : TestFamily)

lemma single_component (W : IsWightman T) (c : conserved T z y)
    (h : ∀ n (f : ↥(B.atRadius n)) b, singleAt T z y 0 n b f = varied T w 0 b f) :
    ActsOnScalar c w 0 := by
  intro b f hf
  obtain ⟨n,hn⟩ := supported.exists hf
  have hr : OperatorPath (singleAt T z y 0 n b) :=
    OperatorPath.action (regular_field W (.bilinear b))
      (current_adj (kin W) z y 3 (Fin.castAdd 2 0) (standard (innerIndex n))) 1
  have he (u v : T.domain) :
      ⟪(u:T.H),(singleAt T z y 0 n b f v:T.H)⟫_ℂ = ⟪(u:T.H),(varied T w 0 b f v:T.H)⟫_ℂ := by
    rw [varied_inner]
    have hc := isClosed_eq ((continuous_const (y:=(u:T.H))).inner (𝕜:=ℂ) (hr v).continuous)
      (continuous_variation W w 0 b u v)
    refine closure_minimal ?_ hc (B.dense n hn)
    intro g hg
    change ⟪(u:T.H),(singleAt T z y 0 n b g v:T.H)⟫_ℂ = variation T w 0 b g u v
    rw [h n ⟨g,hg⟩ b,varied_inner]
  filter_upwards [field_at (kin W) (direct c 0) (.bilinear b) hn] with i hi
  change singleAt T z y 0 n b f = δ (source c 0 i) (T.field (.bilinear b) f) 1 at hi
  rw [← hi]
  apply LinearMap.ext
  intro v
  exact Subtype.ext ((domain_dense (base W)).eq_of_inner_right ℂ fun u hu => he ⟨u,hu⟩ v)

theorem two_variations (W : IsWightman T) (c : conserved T z y)
    (h : ∀ n (f : ↥(B.atRadius n)) b, singleAt T z y 0 n b f = varied T w 0 b f) :
    FiniteSingle (kin W) z y w := by
  have ha : ∀ α, ActsOnScalar c w α := by
    have he := B.single_component W c h
    intro α
    fin_cases α
    · exact he
    · exact he.rotate (kin W)
  apply (finite_single_iff _ c w).mpr
  intro α b f hf u v _ _
  filter_upwards [ha α b f hf] with i hi
  exact (congrArg (fun J : Op T => ⟪(vec (kin W) u:T.H),(J (vec (kin W) v):T.H)⟫_ℂ) hi).trans
    (varied_inner ..)

end TestFamily
end ChargeLimit.Physical
