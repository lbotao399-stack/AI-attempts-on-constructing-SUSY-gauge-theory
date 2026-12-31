import ChargeLimit.Signs
import D4Bridge.TestComplete

/-!
A Baire argument on the Schwartz space. The only borrowed result is
test_complete from the two D4Bridge modules pinned in the replay. No
hypothesis or result about a gap, sector selection or a lattice is used.
-/
noncomputable section
open Paper Filter Set
open scoped Topology Uniformity InnerProductSpace
namespace ChargeLimit

theorem test_baire : BaireSpace Test := by
  letI : (𝓤 Test).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  letI : CompleteSpace Test := XuGap.NativeSchwartz.test_complete X
  infer_instance

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-- Norm sublevels are weakly closed even on an incomplete domain.
Here only vectors in the domain appear as testing bras. -/
lemma weak_closed_ball (F : Test →ₗ[ℂ] D)
    (hc : ∀ v, Continuous fun f => ⟪v,F f⟫_ℂ) {R : ℝ} (hR : 0 ≤ R) :
    IsClosed {f | ‖F f‖ ≤ R} := by
  have he : {f | ‖F f‖ ≤ R} = ⋂ v, {f | ‖⟪v,F f⟫_ℂ‖ ≤ ‖v‖*R} := by
    ext f
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro h v
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    · intro h
      by_cases hz : F f = 0
      · simpa [hz]
      have hb := h (F f)
      rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _),sq] at hb
      exact le_of_mul_le_mul_left hb (norm_pos_iff.mpr hz)
  rw [he]
  exact isClosed_iInter fun v => isClosed_le (hc v).norm continuous_const

set_option maxHeartbeats 550000 in
/-- A pointwise polynomial family has one locally uniform polynomial
bound. Its order can depend on all the fixed external insertions. -/
lemma common_ball (F : ℕ → Test →ₗ[ℂ] D)
    (hc : ∀ n v, Continuous fun f => ⟪v,F n f⟫_ℂ)
    (hg : ∀ f, Growth fun n => ‖F n f‖) :
    ∃ k : ℕ, ∃ ε > (0:ℝ), ∃ s : Finset (ℕ × ℕ), ∀ f : Test, cost s f < ε →
      ∀ n, ‖F n f‖ ≤ (2*k:ℝ) * length n ^ k := by
  let S (k : ℕ) := ⋂ n, {f | ‖F n f‖ ≤ (k:ℝ)*length n ^ k}
  have hcl (k : ℕ) : IsClosed (S k) := isClosed_iInter fun n =>
    weak_closed_ball (F n) (hc n) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (length_pos n).le _))
  have hall : ⋃ k, S k = univ := by
    apply eq_univ_of_forall
    intro f
    obtain ⟨j,C,hC,h⟩ := hg f
    obtain ⟨m,hm⟩ := exists_nat_ge C
    refine mem_iUnion.mpr ⟨max m j,mem_iInter.mpr fun n => (h n).trans ?_⟩
    exact mul_le_mul (hm.trans (Nat.cast_le.mpr (le_max_left _ _)))
      (pow_le_pow_right₀ (length_one n) (le_max_right _ _))
      (pow_nonneg (length_pos n).le _) (Nat.cast_nonneg _)
  letI := test_baire
  obtain ⟨k,f,hf⟩ := nonempty_interior_of_iUnion_of_closed hcl hall
  have hf' := interior_subset hf
  obtain ⟨s,ε,hε,hs⟩ :=
    ((schwartz_withSeminorms ℂ X ℂ).mem_nhds_iff f (S k)).mp (mem_interior_iff_mem_nhds.mp hf)
  refine ⟨k,ε,hε,s,fun g h n => ?_⟩
  have hg' : g + f ∈ S k := by
    apply hs
    rw [Seminorm.mem_ball,add_sub_cancel_right]
    refine lt_of_le_of_lt (Seminorm.finset_sup_apply_le (cost_nonneg s g) ?_) h
    exact fun ij hij => Finset.single_le_sum (f:=fun m : ℕ × ℕ => jet m.1 m.2 g)
      (fun _ _ => apply_nonneg _ _) hij
  have h₁ : ‖F n (g+f)‖ ≤ (k:ℝ)*length n ^ k := mem_iInter.mp hg' n
  have h₂ : ‖F n f‖ ≤ (k:ℝ)*length n ^ k := mem_iInter.mp hf' n
  have ht := norm_sub_le (F n (g+f)) (F n f)
  rw [map_add,add_sub_cancel_right] at ht
  rw [map_add] at h₁
  linarith

theorem uniform_cost (F : ℕ → Test →ₗ[ℂ] D)
    (hc : ∀ n v, Continuous fun f => ⟪v,F n f⟫_ℂ)
    (hg : ∀ f, Growth fun n => ‖F n f‖) :
    ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ), ∀ f n,
      ‖F n f‖ ≤ (C * length n ^ k) * cost s f := by
  obtain ⟨k,ε,hε,s,ha⟩ := common_ball F hc hg
  let t := insert (0,0) s
  refine ⟨k,4*k/ε,by positivity,t,?_⟩
  intro f n
  by_cases hf : f = 0
  · subst f
    simp [cost]
  have ht : 0 < cost t f := by
    by_contra! h
    have hz : jet 0 0 f ≤ 0 := (Finset.single_le_sum (f:=fun m : ℕ × ℕ => jet m.1 m.2 f)
      (fun _ _ => apply_nonneg _ _) (show (0,0) ∈ t by simp [t])).trans h
    apply hf
    ext x
    have he := (f.le_seminorm ℂ 0 0 x).trans hz
    simpa using he
  let r := ε / (2 * cost t f)
  have hr : 0 < r := by unfold r; positivity
  have hb : cost s f ≤ cost t f := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_insert _ _) (fun _ _ _ => apply_nonneg _ _)
  have hs : cost s ((r:ℂ) • f) < ε := by
    simp only [cost,map_smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,← Finset.mul_sum]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb hr.le)
    dsimp [r]
    field_simp
    linarith
  have he := ha _ hs n
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at he
  apply le_of_mul_le_mul_left _ hr
  refine he.trans_eq ?_
  dsimp [r]
  field_simp
  ring

namespace Physical
variable {T : QuantumTheory}

/-- Graph seminorms for every fixed product, including the empty word. -/
def graph (T : QuantumTheory) : Scale T.domain where
  Index := Word
  q w := (normSeminorm ℂ T.domain).comp (product T w)
  root := []
  base _ := le_rfl

def insertion (W : Kinematics T) (w : Word) (l : Paper.Field) (u : T.domain) :
    Test →ₗ[ℂ] T.domain where
  toFun f := product T w (T.field l f u)
  map_add' f g := by
    have he : T.field l (f+g) u = T.field l f u + T.field l g u := by
      simpa using W.linear l 1 f g u
    rw [he,map_add]
  map_smul' z f := by rw [field_smul W,map_smul]; rfl

def Tempered (T : QuantumTheory) : Prop :=
  ∀ l (ψ χ : T.domain), Continuous fun f => ⟪(ψ:T.H),T.field l f χ⟫_ℂ

lemma continuous_insertion (W : Kinematics T) (ht : Tempered T) (w : Word) (l : Paper.Field)
    (u v : T.domain) : Continuous fun f => ⟪v,insertion W w l u f⟫_ℂ := by
  convert ht l (reverseProduct T w v) u using 1
  exact funext fun f => ((product_adj W w) v (T.field l f u)).symm

lemma product_append (T : QuantumTheory) (a b : Word) :
    product T (a ++ b) = product T a * product T b := by
  induction a with
  | nil => simp [product]
  | cons e a ih => rcases e with ⟨l,f⟩; simp [product,ih,mul_assoc]

theorem graph_field (W : Kinematics T) (ht : Tempered T) (l : Paper.Field) :
    (graph T).TameField (T.field l) := by
  intro f u hf hu w
  change Word at w
  let F := fun n => insertion W w l (u n)
  obtain ⟨k,C,hC,s,h⟩ := uniform_cost F (fun n => continuous_insertion W ht w l (u n))
    (fun g => by
      have h := hu (w ++ [(l,g)])
      change Growth (fun n => ‖product T (w ++ [(l,g)]) (u n)‖) at h
      simp only [product_append,product,mul_one,Module.End.mul_apply] at h
      exact h)
  have hp : Growth (fun n => C * length n ^ k) := ⟨k,C,hC,fun _ => le_rfl⟩
  exact (hp.mul (hf.cost s) (fun _ => cost_nonneg ..)).mono fun n => h (f n) n

def graphEnergy (W : Kinematics T) (ht : Tempered T) : Energy T :=
  ⟨graph T,graph_field W ht⟩

end Physical
end ChargeLimit
