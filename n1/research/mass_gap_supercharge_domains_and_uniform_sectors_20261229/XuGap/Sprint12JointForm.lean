import XuGap.Sprint12CutAdjoints

/-!
# Four real supercharges on the finite-energy form domain

The index (i,false) denotes Qᵢ + barᵢ and (i,true) denotes i(Qᵢ − barᵢ).
This is the unhalved basis of originalRealCharge851. All cuts refer to P₀.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.Sprint12
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {P : ℝ → H →L[ℂ] H} (S : Superalgebra D)

abbrev Index := Fin 2 × Bool

def realQ (k : Index) : Module.End ℂ D :=
  if k.2 then Complex.I • (S.Q k.1 - S.bar k.1) else S.Q k.1 + S.bar k.1

variable (r : EnergyCut (S.P 0) P)

theorem chiralPair (i : Fin 2) : Pair r (S.Q i) (S.bar i) :=
  ⟨S.dense, S.adj i,
   fun n x => (S.preserve r (Nat.cast_nonneg n) (r.core_fixed (Nat.cast_nonneg n) x) i).1,
   fun n x => (S.preserve r (Nat.cast_nonneg n) (r.core_fixed (Nat.cast_nonneg n) x) i).2⟩

theorem realPair (k : Index) : Pair r (realQ S k) (realQ S k) := by
  rcases k with ⟨i,b⟩
  have pres (n : ℕ) (x : H) :
      P n (realQ S (i,b) (cut r n x)) = (realQ S (i,b) (cut r n x) : H) := by
    cases b <;> simp [realQ, (chiralPair S r i).left n x, (chiralPair S r i).right n x]
  refine ⟨S.dense, ?_, pres, pres⟩
  intro u v
  cases b
  · simp [realQ, inner_add_left, inner_add_right, S.adj, S.adj_bar, add_comm]
  · simp [realQ, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      S.adj, S.adj_bar, Complex.conj_I]
    ring

theorem coreCost (u : D) :
    (∑ k : Index, ‖realQ S k u‖^2) = 8 * (⟪u,S.P 0 u⟫_ℂ).re := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i, 2 * (‖S.Q i u‖^2 + ‖S.bar i u‖^2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa [Fintype.sum_bool, realQ, norm_smul, pow_two, add_comm] using
        parallelogram_law_with_norm ℂ (S.Q i u) (S.bar i u)
    _ = _ := by rw [← Finset.mul_sum, S.charge_cost]; ring

def cutEnergy (x : H) (n : ℕ) : ℝ :=
  (⟪cut r n x,S.P 0 (cut r n x)⟫_ℂ).re

/-- The spectral-cut definition of D(H^(1/2)), independent of all charge graphs. -/
def Form (x : H) : Prop := ∃ K : ℝ, ∀ n, cutEnergy S r x n ≤ K

def energy (x : H) : ℝ := ⨆ n : ℕ, cutEnergy S r x n

variable [CompleteSpace H]

include r in
theorem chiralAdjoints (i : Fin 2) :
    (op (S.Q i)).closure.adjoint = (op (S.bar i)).closure ∧
    (op (S.bar i)).closure.adjoint = (op (S.Q i)).closure :=
  ⟨(chiralPair S r i).closure_adjoint, (chiralPair S r i).flip.closure_adjoint⟩

include r in
theorem selfAdjoint (k : Index) :
    (op (realQ S k)).IsClosable ∧ IsSelfAdjoint (op (realQ S k)).closure :=
  ⟨(realPair S r k).closable, (realPair S r k).closure_adjoint⟩

theorem chiralDomain (x : H) :
    (∀ i, x ∈ (op (S.Q i)).closure.domain ∧ x ∈ (op (S.bar i)).closure.domain) ↔
    Form S r x := by
  constructor
  · intro h
    choose K a using fun i => ((chiralPair S r i).domain_iff x).mp (h i).1
    choose L b using fun i => ((chiralPair S r i).flip.domain_iff x).mp (h i).2
    refine ⟨(∑ i, (K i + L i)) / 4, fun n => ?_⟩
    rw [cutEnergy, le_div_iff₀ (by norm_num : (0:ℝ) < 4), mul_comm, ← S.charge_cost]
    exact Finset.sum_le_sum fun i _ => add_le_add (a i n) (b i n)
  rintro ⟨K,h⟩ i
  have z (n : ℕ) := (S.component (cut r n x) i).trans
    (mul_le_mul_of_nonneg_left (h n) (by norm_num : (0:ℝ) ≤ 4))
  exact ⟨((chiralPair S r i).domain_iff x).mpr
    ⟨4*K,fun n => (le_add_of_nonneg_right (sq_nonneg _)).trans (z n)⟩,
    ((chiralPair S r i).flip.domain_iff x).mpr
    ⟨4*K,fun n => (le_add_of_nonneg_left (sq_nonneg _)).trans (z n)⟩⟩

theorem realDomain (x : H) :
    (∀ k : Index, x ∈ (op (realQ S k)).closure.domain) ↔ Form S r x := by
  constructor
  · intro h
    choose K a using fun k => ((realPair S r k).domain_iff x).mp (h k)
    refine ⟨(∑ k, K k) / 8, fun n => ?_⟩
    rw [cutEnergy, le_div_iff₀ (by norm_num : (0:ℝ) < 8), mul_comm, ← coreCost]
    exact Finset.sum_le_sum fun k _ => a k n
  rintro ⟨K,h⟩ k
  apply ((realPair S r k).domain_iff x).mpr
  refine ⟨8*K,fun n => ?_⟩
  have t := mul_le_mul_of_nonneg_left (h n) (by norm_num : (0:ℝ) ≤ 8)
  rw [cutEnergy, ← coreCost] at t
  exact (Finset.single_le_sum (f := fun j => ‖realQ S j (cut r n x)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans t

/-- Graph of the column, with one input for all four outputs. -/
def column (x : H) (y : Index → H) : Prop :=
  ∀ k, (x,y k) ∈ (op (realQ S k)).closure.graph

def coreColumn : Set (H × (Index → H)) :=
  Set.range fun u : D => ((u : H),fun k => (realQ S k u : H))

include r in
theorem jointClosure (x : H) (y : Index → H) :
    (x,y) ∈ closure (coreColumn S) ↔ column S x y := by
  constructor
  · intro hx k
    have hc := (realPair S r k).closable.closure_isClosed
    have f : Continuous (fun p : H × (Index → H) => (p.1,p.2 k)) :=
      continuous_fst.prodMk ((continuous_apply k).comp continuous_snd)
    refine closure_minimal ?_ (IsClosed.preimage f hc) hx
    rintro _ ⟨u,rfl⟩
    exact LinearPMap.le_graph_of_le (op (realQ S k)).le_closure
      ((op (realQ S k)).mem_graph u)
  · intro h
    have a : Tendsto (fun n : ℕ => fun k => P n (y k)) atTop (𝓝 y) :=
      tendsto_pi_nhds.mpr fun k => exhaust r S.dense (y k)
    refine mem_closure_of_tendsto ((exhaust r S.dense x).prodMk_nhds a) ?_
    filter_upwards with n
    exact ⟨cut r n x, Prod.ext rfl (funext fun k => ((realPair S r k).graphCut (h k) n).symm)⟩

theorem columnDomain (x : H) : (∃ y, column S x y) ↔ Form S r x := by
  rw [← realDomain]
  constructor
  · rintro ⟨y,h⟩ k
    obtain ⟨v,hv,_⟩ := (op (realQ S k)).closure.mem_graph_iff.mp (h k)
    change (v : H) = x at hv
    exact hv ▸ v.property
  · intro h
    exact ⟨fun k => (op (realQ S k)).closure ⟨x,h k⟩,
      fun k => (op (realQ S k)).closure.mem_graph ⟨x,h k⟩⟩

theorem cutCost {x : H} {y : Index → H} (h : column S x y) (n : ℕ) :
    (∑ k : Index, ‖P n (y k)‖^2) = 8 * cutEnergy S r x n := by
  simp_rw [fun k => (realPair S r k).graphCut (h k) n, Submodule.norm_coe]
  exact coreCost S (cut r n x)

theorem formLimit {x : H} {y : Index → H} (h : column S x y) :
    Tendsto (cutEnergy S r x) atTop (𝓝 ((∑ k, ‖y k‖^2) / 8)) := by
  have ht : Tendsto (fun n : ℕ => ∑ k, ‖P n (y k)‖^2) atTop (𝓝 (∑ k, ‖y k‖^2)) :=
    tendsto_finset_sum _ fun k _ => (exhaust r S.dense (y k)).norm.pow 2
  convert ht.div_const 8 using 1
  funext n
  rw [cutCost S r h n]
  ring

theorem jointCost {x : H} {y : Index → H} (h : column S x y) :
    (∑ k, ‖y k‖^2) = 8 * energy S r x := by
  have ub (n : ℕ) : cutEnergy S r x n ≤ (∑ k, ‖y k‖^2) / 8 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8), mul_comm, ← cutCost S r h]
    exact Finset.sum_le_sum fun k _ =>
      pow_le_pow_left₀ (norm_nonneg _) (r.core_contract (Nat.cast_nonneg n) (y k)) 2
  have hb : BddAbove (Set.range (cutEnergy S r x)) := ⟨_,Set.forall_mem_range.mpr ub⟩
  have eq : energy S r x = (∑ k, ‖y k‖^2) / 8 :=
    le_antisymm (ciSup_le ub) (le_of_tendsto (formLimit S r h)
      (Eventually.of_forall fun n => le_ciSup hb n))
  rw [eq]
  ring

end XuGap.Sprint12

#print axioms XuGap.Sprint12.chiralPair
#print axioms XuGap.Sprint12.realPair
#print axioms XuGap.Sprint12.coreCost
#print axioms XuGap.Sprint12.chiralAdjoints
#print axioms XuGap.Sprint12.selfAdjoint
#print axioms XuGap.Sprint12.chiralDomain
#print axioms XuGap.Sprint12.realDomain
#print axioms XuGap.Sprint12.jointClosure
#print axioms XuGap.Sprint12.columnDomain
#print axioms XuGap.Sprint12.cutCost
#print axioms XuGap.Sprint12.formLimit
#print axioms XuGap.Sprint12.jointCost
