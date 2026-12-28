import LocalBounds.WilsonModes
/-! Linearity and equivariance can be imposed on the measured
pairings up to scalar errors tending to zero. The normalized
Wilson columns then satisfy the exact identities in the original
point-field space, at every index, even for redundant expansions. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V W I : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {n : ℕ} {c : Fin n → ℝ → ℂ} {a b : Fin n → ℂ}
    {X Y : Fin n → V} {P : Separated I V}

variable {B : Type} [AddCommGroup B] [Module ℂ B] {M : AngularWord P B}

def Compose.angularTestLinear (T : B → I → ℝ → ℂ) : Prop :=
  (∀ b b' j, Tendsto (fun t => T (b+b') j t - (T b j t + T b' j t)) atTop (𝓝 0)) ∧
  ∀ (r : ℂ) b j, Tendsto (fun t => T (r • b) j t - r * T b j t) atTop (𝓝 0)

def Compose.angularTestTransform (P : Separated I V) (T : B → I → ℝ → ℂ)
    (C : Module.End ℂ V) (L : B → B) (r : ℂ) : Prop :=
  ∀ j, ∃ j', (∀ x, P.eval j (C x) = P.eval j' x) ∧
    ∀ b, Tendsto (fun t => T b j' t - r * T (L b) j t) atTop (𝓝 0)

theorem Compose.reduced_add (linear : angularTestLinear M.test) (u v : B) (k : Fin M.n) :
    reduceFields M.c (M.field (u+v)) k =
      reduceFields M.c (M.field u) k + reduceFields M.c (M.field v) k := by
  apply P.detects
  intro j
  have h := weak_detect (weak_word M (u+v) j)
    (weak_sum (weak_word M u j) (weak_word M v j)) (linear.1 u v j)
  rw [map_add,reduce_evaluation,reduce_evaluation,reduce_evaluation,h,map_add,Pi.add_apply]

theorem Compose.reduced_smul (linear : angularTestLinear M.test) (r : ℂ) (u : B) (k : Fin M.n) :
    reduceFields M.c (M.field (r • u)) k = r • reduceFields M.c (M.field u) k := by
  apply P.detects
  intro j
  have h := weak_detect (weak_word M (r • u) j)
    (weak_multiple (weak_word M u j) r) (linear.2 r u j)
  rw [map_smul,reduce_evaluation,reduce_evaluation,h,map_smul,Pi.smul_apply]

def Compose.reducedTable (M : AngularWord P B) (linear : angularTestLinear M.test) :
    B →ₗ[ℂ] (Fin M.n → V) where
  toFun b := reduceFields M.c (M.field b)
  map_add' u v := funext (reduced_add linear u v)
  map_smul' r u := funext (reduced_smul linear r u)

theorem Compose.reduced_transform (linear : angularTestLinear M.test)
    {C : Module.End ℂ V} {L : B → B} {r : ℂ}
    (cov : angularTestTransform P M.test C L r) (b : B) (k : Fin M.n) :
    C (reducedTable M linear b k) = r • reducedTable M linear (L b) k := by
  apply P.detects
  intro j
  obtain ⟨j',eq,small⟩ := cov j
  have h := weak_detect (weak_word M b j') (weak_multiple (weak_word M (L b) j) r) (small b)
  change P.eval j (C (reduceFields M.c (M.field b) k)) =
    P.eval j (r • reduceFields M.c (M.field (L b)) k)
  rw [eq,map_smul,reduce_evaluation,reduce_evaluation,h,map_smul,Pi.smul_apply]

#print axioms XuGap.Compose.reduced_add
#print axioms XuGap.Compose.reduced_smul
#print axioms XuGap.Compose.reduced_transform
end XuGap
