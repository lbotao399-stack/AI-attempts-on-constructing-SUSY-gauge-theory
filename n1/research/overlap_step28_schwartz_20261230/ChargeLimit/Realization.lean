import ChargeLimit.WordTheory
import ChargeLimit.Ergodic

/-! Every sector realizes the same scalar matrix. This also identifies
the action obtained by completion with its given Poincaré action. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.GNS
open Physical Ordered
namespace Realization
variable {T : QuantumTheory} (V : Kinematics T)

def evaluation : Formal →ₗ[ℂ] T.H :=
  Finsupp.linearCombination ℂ fun w => (vec V w:T.H)

@[simp] lemma evaluation_ket (w : Word) : evaluation V (ket w) = vec V w := by
  unfold evaluation ket
  rw [Finsupp.linearCombination_single,one_smul]

lemma inner_eq (u v : Word) :
    ⟪(vec V u:T.H),(vec V v:T.H)⟫_ℂ = entry (vacuumNumber V) u v := by
  induction u generalizing v with
  | nil => rfl
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    change ⟪(T.field l f (vec V w):T.H),(vec V v:T.H)⟫_ℂ = _
    rw [V.adjoint l f (mirror f) _ _ (fun _ => rfl),entry]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (ih ((j,mirror f)::v))

theorem pairing (u v : Formal) :
    ⟪evaluation V u,evaluation V v⟫_ℂ = gram (entry (vacuumNumber V)) u v :=
  pairing_of_basis (fun w => (vec V w:T.H)) _ (inner_eq V) _ _

lemma positive : Positive (entry (vacuumNumber V)) :=
  positive_of_basis (fun w => (vec V w:T.H)) _ (inner_eq V)

def domainEval : Formal →ₗ[ℂ] T.domain :=
  Finsupp.linearCombination ℂ (vec V)

@[simp] lemma domainEval_ket (w : Word) : domainEval V (ket w) = vec V w := by
  unfold domainEval ket
  rw [Finsupp.linearCombination_single,one_smul]

@[simp] lemma domainEval_val (u : Formal) : (domainEval V u:T.H) = evaluation V u := by
  induction u using atom_induction with
  | hz => simp
  | ha u v hu hv => rw [map_add,Submodule.coe_add,hu,hv,map_add]
  | hs z w => rw [map_smul,map_smul,Submodule.coe_smul,domainEval_ket,evaluation_ket]

lemma prepend_eval (l : Paper.Field) (f : Test) (u : Formal) :
    domainEval V (prepend l f u) = T.field l f (domainEval V u) := by
  induction u using atom_induction with
  | hz => simp
  | ha u v hu hv => simp only [map_add,hu,hv]
  | hs z w =>
    simp only [map_smul,prepend_ket,domainEval_ket]
    rfl

lemma move_eval (a : X) (A : Spin) (w : Word) :
    domainEval V (basisMotion a A w) = act V a A (vec V w) := by
  induction w with
  | nil => rw [basisMotion,domainEval_ket]; exact (fixed V a A).symm
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    change _ = act V a A (T.field l f (vec V w))
    simp only [basisMotion,map_sum,map_smul,prepend_eval,ih,CoreDomain.covariance_D]

lemma move (a : X) (A : Spin) (v : Formal) :
    evaluation V (motion a A v) = T.poincare a A (evaluation V v) := by
  induction v using atom_induction with
  | hz => simp
  | ha u v hu hv => simp only [map_add,hu,hv]
  | hs z w =>
    rw [map_smul,map_smul,map_smul,map_smul,motion_ket,evaluation_ket,
      ← domainEval_val,move_eval,act_val]

theorem invariant : Invariant (entry (vacuumNumber V)) := by
  intro a A u v
  rw [← motion_ket,← motion_ket,← pairing,move,move,LinearIsometryEquiv.inner_map_map,
    evaluation_ket,evaluation_ket,inner_eq]

variable (W : SectorBase T)

lemma total : DenseRange (evaluation (kinBase W)) := by
  apply W.cyclic.mono
  change _ ≤ (evaluation (kinBase W)).range
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact ⟨ket w,by rw [evaluation_ket,vec,product_word]; rfl⟩

def space : Space (entry (vacuumNumber (kinBase W))) where
  H := T.H
  embed := evaluation (kinBase W)
  pairing := pairing (kinBase W)
  dense := total W

lemma intertwine (h : Invariant (entry (vacuumNumber (kinBase W)))) (a : X) (A : Spin)
    (u : T.H) : (space W).U h a A u = T.poincare a A u := by
  refine (total W).induction_on u (isClosed_eq ((space W).U h a A).continuous
    (T.poincare a A).continuous) ?_
  intro v
  exact ((space W).U_embed h a A v).trans (move (kinBase W) a A v)

end Realization
end ChargeLimit.GNS
