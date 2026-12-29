import XuGap.ChargeBounds
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Maximal charge graphs from the physical energy cuts

Use only the original common core and EnergyCut. No prior closed operators,
nested sequence of cuts, energy-form core, or strong exhaustion are assumed.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap.Sprint12
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {G : Module.End ℂ D} {P : ℝ → H →L[ℂ] H}

def op (A : Module.End ℂ D) : H →ₗ.[ℂ] H :=
  ⟨D, D.subtype.comp A⟩

def cut (r : EnergyCut G P) (n : ℕ) : H →ₗ[ℂ] D :=
  r.core (Nat.cast_nonneg n)

theorem exhaust (r : EnergyCut G P) (hd : Dense (D : Set H)) (x : H) :
    Tendsto (fun n : ℕ => P n x) atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε he
  obtain ⟨u,hu,huε⟩ := hd.exists_dist_lt x (show 0 < ε / 4 by positivity)
  let v : D := ⟨u,hu⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * ‖(G v : H)‖ / ε)
  refine ⟨N, fun n hn => ?_⟩
  have h : 4 * ‖(G v : H)‖ < (n : ℝ) * ε :=
    (div_lt_iff₀ he).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have c (y : H) : ‖P n y‖ ≤ ‖y‖ := r.core_contract (Nat.cast_nonneg n) y
  have a := (r.high n (Nat.cast_nonneg n) v).trans (norm_sub_le _ _)
  have b : ‖(v : H) - P n v‖ < ε / 2 := by
    by_contra! bad
    nlinarith [c (G v), mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have d : dist (P n x) (P n v) ≤ dist x (v : H) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact c _
  rw [← dist_eq_norm, dist_comm] at b
  change dist x (v : H) < ε / 4 at huε
  linarith [dist_triangle (P n x) (P n v) x, dist_triangle (P n v) (v : H) x,
    dist_comm (v : H) x]

/-- Only preservation on the range of each projection is required. -/
structure Pair (r : EnergyCut G P) (A B : Module.End ℂ D) : Prop where
  dense : Dense (D : Set H)
  dual : ∀ u v : D, ⟪A u,v⟫_ℂ = ⟪u,B v⟫_ℂ
  left : ∀ (n : ℕ) (x : H), P n (A (cut r n x)) = (A (cut r n x) : H)
  right : ∀ (n : ℕ) (x : H), P n (B (cut r n x)) = (B (cut r n x) : H)

namespace Pair
variable {r : EnergyCut G P} {A B : Module.End ℂ D} (h : Pair r A B)

theorem flip : Pair r A B → Pair r B A := by
  intro k
  refine ⟨k.dense, ?_, k.right, k.left⟩
  intro u v
  rw [← inner_conj_symm, ← k.dual, inner_conj_symm]

variable [CompleteSpace H]
include h

theorem adjointCut (x : (op B).adjoint.domain) (n : ℕ) :
    P n ((op B).adjoint x) = (A (cut r n x) : H) := by
  let y := (op B).adjoint x
  have hd : Dense ((op B).domain : Set H) := h.dense
  apply ext_inner_right ℂ
  intro z
  rw [r.hermitian n (Nat.cast_nonneg n), ← h.left n x,
    r.hermitian n (Nat.cast_nonneg n)]
  change ⟪y,(cut r n z : H)⟫_ℂ = ⟪A (cut r n x),cut r n z⟫_ℂ
  rw [h.dual]
  change _ = ⟪P n x,(B (cut r n z) : H)⟫_ℂ
  rw [r.hermitian n (Nat.cast_nonneg n), h.right]
  exact LinearPMap.adjoint_isFormalAdjoint hd x (cut r n z)

/-- Equality before choosing the single-valued closure. -/
theorem exactGraph :
    (op A).graph.topologicalClosure = (op B).adjoint.graph := by
  apply le_antisymm
  · intro p hp
    have he (v : D) : ⟪p.2,(v : H)⟫_ℂ = ⟪p.1,(B v : H)⟫_ℂ := by
      have hc : IsClosed {z : H × H | ⟪z.2,(v : H)⟫_ℂ = ⟪z.1,(B v : H)⟫_ℂ} :=
        isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
      refine closure_minimal (s := ((op A).graph : Set (H × H))) ?_ hc hp
      intro z hz
      obtain ⟨u,rfl⟩ := (op A).mem_graph_iff'.mp hz
      exact h.dual u v
    have hy := (op B).mem_adjoint_domain_of_exists p.1 ⟨p.2,he⟩
    have hd : Dense ((op B).domain : Set H) := h.dense
    exact (op B).adjoint.mem_graph_iff.mpr
      ⟨⟨p.1,hy⟩,rfl,LinearPMap.adjoint_apply_eq hd _ he⟩
  · intro p hp
    obtain ⟨x,rfl⟩ := (op B).adjoint.mem_graph_iff'.mp hp
    let y := (op B).adjoint x
    refine mem_closure_of_tendsto ((exhaust r h.dense x).prodMk_nhds (exhaust r h.dense y)) ?_
    filter_upwards with n
    rw [h.adjointCut x n]
    exact (op A).mem_graph (cut r n x)

theorem closable : (op A).IsClosable := ⟨_,h.exactGraph⟩

theorem maximal : (op A).closure = (op B).adjoint := by
  apply LinearPMap.eq_of_eq_graph
  rw [← h.closable.graph_closure_eq_closure_graph, h.exactGraph]

theorem closure_adjoint : (op A).closure.adjoint = (op B).closure := by
  have hd : Dense ((op A).domain : Set H) := h.dense
  have hd' : Dense ((op A).closure.domain : Set H) := hd.mono (op A).le_closure.1
  apply le_antisymm
  · rw [h.flip.maximal]
    apply LinearPMap.IsFormalAdjoint.le_adjoint hd
    intro u v
    have t := LinearPMap.le_graph_of_le (op A).le_closure ((op A).mem_graph u)
    obtain ⟨w,hw,he⟩ := (op A).closure.mem_graph_iff.mp t
    change (w : H) = (u : H) at hw
    change (op A).closure w = (op A) u at he
    rw [← he, ← hw]
    exact (LinearPMap.adjoint_isFormalAdjoint hd').symm w v
  · apply LinearPMap.IsFormalAdjoint.le_adjoint hd'
    rw [h.maximal]
    intro u v
    have hc : IsClosed {z : H × H | ⟪(op B).adjoint u,z.1⟫_ℂ = ⟪(u : H),z.2⟫_ℂ} :=
      isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
    have t := (op B).closure.mem_graph v
    rw [← h.flip.closable.graph_closure_eq_closure_graph] at t
    refine closure_minimal (s := ((op B).graph : Set (H × H))) ?_ hc t
    intro z hz
    obtain ⟨w,rfl⟩ := (op B).mem_graph_iff'.mp hz
    exact LinearPMap.adjoint_isFormalAdjoint (show Dense ((op B).domain : Set H) from h.dense) u w

theorem graphCut {x y : H} (hg : (x,y) ∈ (op A).closure.graph) (n : ℕ) :
    P n y = (A (cut r n x) : H) := by
  rw [h.maximal] at hg
  obtain ⟨v,hx,hy⟩ := (op B).adjoint.mem_graph_iff.mp hg
  change (v : H) = x at hx
  change (op B).adjoint v = y at hy
  rw [← hx, ← hy]
  exact h.adjointCut v n

theorem graph_iff (x y : H) :
    (x,y) ∈ (op A).closure.graph ↔ ∀ n : ℕ, P n y = (A (cut r n x) : H) := by
  refine ⟨h.graphCut, fun t => ?_⟩
  refine h.closable.closure_isClosed.mem_of_tendsto
    ((exhaust r h.dense x).prodMk_nhds (exhaust r h.dense y)) ?_
  filter_upwards with n
  rw [t n]
  exact LinearPMap.le_graph_of_le (op A).le_closure ((op A).mem_graph (cut r n x))

/-- A bounded family of cut images suffices by testing the partner on
the original core. This avoids a weak compactness or nesting hypothesis. -/
theorem domain_iff (x : H) :
    x ∈ (op A).closure.domain ↔ ∃ K : ℝ, ∀ n : ℕ, ‖A (cut r n x)‖^2 ≤ K := by
  rw [h.maximal]
  constructor
  · intro hx
    let v : (op B).adjoint.domain := ⟨x,hx⟩
    refine ⟨‖(op B).adjoint v‖^2, fun n => ?_⟩
    have hc := r.core_contract (Nat.cast_nonneg n) ((op B).adjoint v)
    change ‖P n ((op B).adjoint v)‖ ≤ _ at hc
    rw [h.adjointCut, Submodule.norm_coe] at hc
    exact pow_le_pow_left₀ (norm_nonneg _) hc 2
  rintro ⟨K,k⟩
  rw [LinearPMap.mem_adjoint_domain_iff]
  refine (((innerₛₗ ℂ x).comp (op B).toFun).mkContinuous (Real.sqrt K) ?_).continuous
  intro u
  change ‖⟪x,(B u : H)⟫_ℂ‖ ≤ Real.sqrt K * ‖u‖
  apply le_of_tendsto ((exhaust r h.dense x).inner tendsto_const_nhds).norm
  filter_upwards with n
  change ‖⟪cut r n x,B u⟫_ℂ‖ ≤ _
  rw [← h.dual]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (k n)) (norm_nonneg _))

end Pair
end XuGap.Sprint12

#print axioms XuGap.Sprint12.exhaust
#print axioms XuGap.Sprint12.Pair.flip
#print axioms XuGap.Sprint12.Pair.adjointCut
#print axioms XuGap.Sprint12.Pair.exactGraph
#print axioms XuGap.Sprint12.Pair.closable
#print axioms XuGap.Sprint12.Pair.maximal
#print axioms XuGap.Sprint12.Pair.closure_adjoint
#print axioms XuGap.Sprint12.Pair.graphCut
#print axioms XuGap.Sprint12.Pair.graph_iff
#print axioms XuGap.Sprint12.Pair.domain_iff
