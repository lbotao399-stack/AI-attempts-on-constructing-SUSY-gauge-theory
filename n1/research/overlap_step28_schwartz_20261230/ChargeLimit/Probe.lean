import ChargeLimit.FiniteTests
import ChargeLimit.Continuity

/-! One countable set of finite Ward tests, with a common choice of
current coefficients across all tests. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Physical
namespace TestFamily
variable (B : TestFamily) {T : QuantumTheory} {W : IsWightman T} {z y w : ℂ}

/-- The support bound, the inserted test and the two spectator words. -/
abbrev Probe := Σ n : ℕ, ↥(B.atRadius n) × B.Code × B.Code

instance : Countable B.Probe := by
  haveI : ∀ n, Countable (↥(B.atRadius n)) := fun n => (B.small n).to_subtype
  unfold Probe
  infer_instance

def spectator (V : Kinematics T) (u : B.Code) : T.domain := vec V (B.decode u)

def pairTest (V : Kinematics T) (J K : ℕ → Op T) (k : Fin 4 → ℂ) (p : B.Probe) : Prop :=
  ∀ l : Paper.Field,
    ⟪(B.spectator V p.2.2.1:T.H),
      (doubleAt J K p.1 l p.2.1 (B.spectator V p.2.2.2):T.H)⟫_ℂ =
      drift k (T.field l p.2.1) (dagger T l p.2.1)
        (B.spectator V p.2.2.1) (B.spectator V p.2.2.2)

/-- Finitely many scalar equalities per probe. -/
structure Checks (V : Kinematics T) (z y w : ℂ) (k : Fin 2 → Fin 2 → Fin 4 → ℂ)
    (p : B.Probe) : Prop where
  div : ∀ α : Fin 4,
    ⟪(B.spectator V p.2.2.1:T.H),
      (divCurrent T z y α p.2.1 (B.spectator V p.2.2.2):T.H)⟫_ℂ = 0
  single : ∀ (α : Fin 2) (b : Bool),
    ⟪(B.spectator V p.2.2.1:T.H),
      (singleAt T z y α p.1 b p.2.1 (B.spectator V p.2.2.2):T.H)⟫_ℂ =
      variation T w α b p.2.1 (B.spectator V p.2.2.1) (B.spectator V p.2.2.2)
  mixed : ∀ α β, B.pairTest V (leftTest T z y α) (rightTest T z y β) (k α β) p
  zero : ∀ α β, B.pairTest V (leftTest T z y α) (leftTest T z y β) 0 p

abbrev Pass (V : Kinematics T) (z y w : ℂ) (p : B.Probe) :=
  B.Checks V z y w mixedWeight p

lemma pair_of_finite {V : Kinematics T} {J K : ℕ → Op T} {k : Fin 4 → ℂ}
    (h : FiniteDouble V J K k) (p : B.Probe) : B.pairTest V J K k p := by
  intro l
  exact h p.1 l p.2.1 (B.inside _ p.2.1.property) _ _
    (B.compact p.2.2.1) (B.compact p.2.2.2)

theorem pass_of_finite {V : Kinematics T} (h : FiniteWard V z y w) (p : B.Probe) :
    B.Pass V z y w p := by
  have hd := B.inside p.1 p.2.1.property
  exact ⟨fun α => h.conserved α p.2.1 (supported.compact hd) _ _
      (B.compact p.2.2.1) (B.compact p.2.2.2),
    fun α b => h.bilinear p.1 α b p.2.1 hd _ _ (B.compact p.2.2.1) (B.compact p.2.2.2),
    fun α β => B.pair_of_finite (h.mixed α β) p,
    fun α β => B.pair_of_finite (h.zero α β) p⟩

lemma from_spectators (W : IsWightman T) {E E' : Op T} (he : Adj E E')
    (h : ∀ u v, ⟪(B.spectator (kin W) u:T.H),(E (B.spectator (kin W) v):T.H)⟫_ℂ = 0)
    (u v : Word) :
    ⟪(vec (kin W) u:T.H),(E (vec (kin W) v):T.H)⟫_ℂ = 0 := by
  revert u
  apply B.extend_word (fun x => ∀ y : Word,
    ⟪(vec (kin W) y:T.H),(E (vec (kin W) x):T.H)⟫_ℂ = 0) _ _ v
  · intro a b l
    rw [Set.setOf_forall]
    exact isClosed_iInter fun y => isClosed_eq (continuous_const.inner
      ((regular_word W a b l).apply he).continuous) continuous_const
  intro d u
  exact B.extend_word (fun y =>
    ⟪(vec (kin W) y:T.H),(E (B.spectator (kin W) d):T.H)⟫_ℂ = 0)
    (fun a b l => isClosed_eq ((regular_word W a b l).continuous.inner continuous_const)
      continuous_const) (fun b => h b d) u

lemma drift_from_spectators (W : IsWightman T) {E E' A C : Op T} (he : Adj E E')
    (ha : Adj A C) (k : Fin 4 → ℂ)
    (h : ∀ u v, ⟪(B.spectator (kin W) u:T.H),(E (B.spectator (kin W) v):T.H)⟫_ℂ =
      drift k A C (B.spectator (kin W) u) (B.spectator (kin W) v))
    (u v : Word) : ⟪(vec (kin W) u:T.H),(E (vec (kin W) v):T.H)⟫_ℂ =
      drift k A C (vec (kin W) u) (vec (kin W) v) := by
  have hv (d : B.Code) (u : Word) :
      ⟪(vec (kin W) u:T.H),(E (B.spectator (kin W) d):T.H)⟫_ℂ =
        drift k A C (vec (kin W) u) (B.spectator (kin W) d) := by
    refine B.extend_word (fun y => ⟪(vec (kin W) y:T.H),(E (B.spectator (kin W) d):T.H)⟫_ℂ =
      drift k A C (vec (kin W) y) (B.spectator (kin W) d)) ?_ (fun b => h b d) u
    intro a b l
    have hr := regular_word W a b l
    simp only [drift,flipped_eq (base W)]
    exact isClosed_eq (hr.continuous.inner continuous_const)
      (((continuous_flipped k _).comp hr.continuous).sub
        ((continuous_flipped k _).comp ((hr.apply ha.symm).continuous)))
  refine B.extend_word (fun y => ⟪(vec (kin W) u:T.H),(E (vec (kin W) y):T.H)⟫_ℂ =
    drift k A C (vec (kin W) u) (vec (kin W) y)) ?_ (fun d => hv d u) v
  intro a b l
  have hr := regular_word W a b l
  exact isClosed_eq (continuous_const.inner (hr.apply he).continuous)
    (((continuous_momentumForm k _).comp (hr.apply ha).continuous).sub
      ((continuous_momentumForm k _).comp hr.continuous))

theorem divergence {k : Fin 2 → Fin 2 → Fin 4 → ℂ}
    (h : ∀ p, B.Checks (kin W) z y w k p) : DivergenceTest (kin W) z y := by
  intro α f hf u v _ _
  obtain ⟨n,hn⟩ := supported.exists hf
  have hc := isClosed_eq (div_continuous (base W) z y α (vec (kin W) u) (vec (kin W) v))
    (continuous_const (y:=(0:ℂ)))
  refine closure_minimal ?_ hc (B.dense n hn)
  intro g hg
  obtain ⟨_,ha⟩ := div_adj (kin W) z y α g
  exact B.from_spectators W ha (fun b d => (h ⟨n,⟨g,hg⟩,b,d⟩).div α) u v

end TestFamily
end ChargeLimit.Physical
