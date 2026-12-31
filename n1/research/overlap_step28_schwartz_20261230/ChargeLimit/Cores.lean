import ChargeLimit.RealClosures
import ChargeLimit.Generator

/-! A dense, flow-invariant subspace of the original domain is already
a core, simultaneously for the generator, for each of the charges and
for every real combination. -/
noncomputable section
open scoped InnerProductSpace
namespace ChargeLimit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D E : Submodule ℂ H} {F : Flow D}

lemma core_of_same_closure {B A : H →ₗ.[ℂ] H} (h : B ≤ A) (he : B.closure = A.closure) :
    A.closure.HasCore B.domain := by
  have hs : B ≤ A.closure := h.trans A.le_closure
  refine ⟨hs.1,?_⟩
  have h' : B ≤ A.closure.domRestrict B.domain := by
    refine ⟨le_inf le_rfl hs.1,?_⟩
    intro x y hy
    exact hs.2 (y:=⟨y.1,y.property.2⟩) hy
  have eq := LinearPMap.eq_of_le_of_domain_eq h'
    (by rw [LinearPMap.domRestrict_domain,inf_eq_left.mpr hs.1])
  rwa [← eq]

def onDomain (h : E ≤ D) (Q : D →ₗ[ℂ] H) : E →ₗ[ℂ] H :=
  Q.comp (Submodule.inclusion h)

lemma onDomain_le (h : E ≤ D) (Q : D →ₗ[ℂ] H) :
    operator (onDomain h Q) ≤ operator Q := by
  refine ⟨h,?_⟩
  intro x y he
  exact congrArg Q (show Submodule.inclusion h x = y from Subtype.ext he)

def Flow.onDomain (F : Flow D) (h : E ≤ D)
    (st : ∀ t (u : E), F.U t u ∈ E) : Flow E where
  U := F.U
  zero := F.zero
  add := F.add
  cont := F.cont
  stable := st
  diff u := F.diff (Submodule.inclusion h u)

lemma Flow.Commutes.onDomain {Q : D →ₗ[ℂ] H} (hQ : F.Commutes Q)
    (h : E ≤ D) (st : ∀ t (u : E), F.U t u ∈ E) :
    (F.onDomain h st).Commutes (ChargeLimit.onDomain h Q) :=
  fun t u => hQ t (Submodule.inclusion h u)

variable [CompleteSpace H]

lemma core_of_pair {Q S : D →ₗ[ℂ] H} (h : E ≤ D) (hd : Dense (E : Set H))
    (ha : ∀ u v : D, ⟪S u,(v:H)⟫_ℂ = ⟪(u:H),Q v⟫_ℂ)
    (hm : (operator (onDomain h Q)).closure = (operator (onDomain h S)).adjoint) :
    (operator Q).closure.HasCore E := by
  have he : (operator (onDomain h S)).IsFormalAdjoint (operator Q) :=
    fun u v => ha (Submodule.inclusion h u) v
  have hs := he.le_adjoint hd
  have hh := LinearPMap.adjoint_isClosed (T:=operator (onDomain h S)) hd
  have hc := hh.isClosable.leIsClosable hs
  apply core_of_same_closure (onDomain_le h Q)
  refine le_antisymm (hc.closure_mono (onDomain_le h Q)) ?_
  rw [hm]
  apply LinearPMap.le_of_le_graph
  rw [← hc.graph_closure_eq_closure_graph]
  exact Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le hs) hh

theorem Flow.generator_core (F : Flow D) (h : E ≤ D) (hd : Dense (E : Set H))
    (st : ∀ t (u : E), F.U t u ∈ E) : (operator F.generator).closure.HasCore E :=
  core_of_pair h hd F.generator_symmetric ((F.onDomain h st).generator_maximal hd)

/-- The graph argument for arbitrary linear combinations uses only
invariance, adjoints and the control on the given domain. -/
theorem Flow.operator_core {Q S : D →ₗ[ℂ] H} {C : ℝ}
    (h : E ≤ D) (hd : Dense (E : Set H)) (st : ∀ t (u : E), F.U t u ∈ E)
    (ha : ∀ u v : D, ⟪S u,(v:H)⟫_ℂ = ⟪(u:H),Q v⟫_ℂ)
    (hq : F.Commutes Q) (hs : F.Commutes S) (hc : F.EnergyControl Q C) :
    (operator Q).closure.HasCore E :=
  core_of_pair h hd ha (maximal hd (fun u v =>
    ha (Submodule.inclusion h u) (Submodule.inclusion h v)) (hq.onDomain h st)
    (hs.onDomain h st) ⟨hc.1,fun u => hc.2 (Submodule.inclusion h u)⟩)

theorem Controlled.common_core {Q S : WeylPair D} (a : Controlled F Q S)
    (h : E ≤ D) (hd : Dense (E : Set H)) (st : ∀ t (u : E), F.U t u ∈ E) :
    (∀ α, (operator (Q α)).closure.HasCore E ∧ (operator (S α)).closure.HasCore E) ∧
    ∀ b, (operator (realForm Q S b)).closure.HasCore E :=
  ⟨fun α =>
    ⟨Flow.operator_core h hd st (a.adj α) (a.commutes α) (a.star_commutes α) (a.control α).1,
     Flow.operator_core h hd st (reverse_inner (a.adj α)) (a.star_commutes α) (a.commutes α)
       (a.control α).2⟩,
   fun b => Flow.operator_core h hd st (real_symmetric a.adj b)
     (real_commutes a.commutes a.star_commutes b) (real_commutes a.commutes a.star_commutes b)
     (a.control_real b)⟩

end ChargeLimit
