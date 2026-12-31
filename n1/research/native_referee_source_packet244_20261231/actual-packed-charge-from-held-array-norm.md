
# Actual original retained unmarked Packed charges from weighted array norms

This tightens PR2368-actual-original-paired-history-prefix-feedback-source-dec31: no need an independent per-entry Lipschitz constant on every held branch. Same original single-grid all-AP physical and heat-comparison fitted trajectories. Exact ScheduleReflection(6),(9), §4(10)–(11), Small boxes(1), original Components(1)/Reset(1) and Startup(1) full packing. Native PairedWords.Charge/Gas/Packing/Exhaustion and actual prefix Feedback U_t already isolated.

At fixed t,d and same held argument w, both actual fitted states use same clipped predicates, same repaired stationary orthogonal P_*(w), same true ordered reference wedge Ψ_{P*}(w), actual graph/regular relative-excitation exterior multiplication, and same physical complete packing restrictions (stable record metadata including support, flags, branch, and genuine occurrence identity; use zeros only for absent entries with unchanged actual grouping). Actual unmarked E_t,K_t coordinate norms (6) imply absolute per-root value and DIFFERENCE of completed signed coefficient groups at fixed t. Precisely ||E_t||,||K_t|| and tilded ≤W_t at unit normalized ball, difference ≤W_t e_t. E_t anchored sum over complete regular local groups, K_t hit sum on true prescribed exceptional branch; outside branch same open/flag predicate gives zero. Both have letter radius h_t≥1, positive cover and profile weights, so actual projected-excitation op norm per entry ≤its absolute coefficient sum. No assumption of cancellation between different physical charts. Assign one actual physical root per regular and one actual hit/anchor per nonempty exceptional support; summing over finite physical roots V_t gives total value ≤2V_t W_t and discrepancy ≤V_t W_t e_t for each bank (fixed constants if a harmless old norm conversion). At fixed retained t all W_t and C fixed uniform N by original fit; e_t≤U_t genuine prefix envelope. This is the actual absolute sum at held w independent of N, not a pointwise smooth derivative in Borel selectors. For regular/graph/clipped scalar combined log operator x,y use actual Small boxes + ScheduleReflection §4 local difference estimate: value ≤C_{d,t}, change ≤C_{d,t} e_t (true stationary reference and clipping fixed, graph contribution actual original grouped absolute matrix rows; if graph is common fixed it cancels exactly). Removed scalar compensation is separate own u_t/ũ_t, not assumed close.

For each actual exceptional stable ID i, f_i,g_i original two projected exterior multipliers. Choose a_i=||f_i||+||g_i||. If U_t>0 take d_i=||f_i−g_i||/U_t, else 0. When U_t=0, actual coordinates equal at t and same branch certificate implies f_i=g_i; equivalently nonnegative total discrepancy ≤C U_t=0 forces each zero. Let b_i=a_i+d_i. Then Charge U_t a_i b_i exactly and ∑b_i≤C_{d,t}. Combined log operator pay c=||x||+||y|| and d=c+||x−y||/U_t in the same manner. exp(d+Σb_i)≤fixed M_{d,t}. This uses genuine original aggregate array norm at same held w, not new independent deterministic per-entry derivative bounds (Packed witnesses can depend on w). Actual true partial/complete packing distinction: for high LevelData t take complete actual F=disjoint X with union assigned J exactly D(w); projected reference and log x are actual compensated source-free density; no fake empty marked entry. For low StartPair s the separate mask-extended common partial unmarked carrier still necessary. Both sides of Packed exact same support restrictions and order for each compatible subset. Original countable actual coefficient convergence via same increasing finite truncations and nonnegative summed majorants → Exhausted. Predicates must be truly common at same held argument (original source); not inferred from arbitrary inequality. Actual source-free assembly and branch/coordinate registration still named mathematical operand.

Tiny native arithmetic leaf on actual selected finite operator bank f,g; no new physical premise beyond existing actual absolute aggregate bound, no heavy replay:
```lean
import PairedWords.Gas
noncomputable section
namespace PairedWords
open scoped BigOperators
variable {A I : Type} [NormedRing A] [Fintype I]

theorem actualHeldChargeBudget
    (f g : I→A) (ε V D : ℝ)
    (he : 0≤ε) (hD : 0≤D)
    (hv : (∑ i, ‖f i‖) + (∑ i, ‖g i‖) ≤ V)
    (hd : (∑ i, ‖f i-g i‖) ≤ ε*D) :
    ∃ a b : I→ℝ,
      (∀ i, Charge ε (a i) (b i) (f i) (g i)) ∧
      (∑ i,b i) ≤ V+D := by
  let a : I→ℝ := fun i => ‖f i‖ + ‖g i‖
  by_cases hp : 0<ε
  · let b : I→ℝ := fun i => a i + ‖f i-g i‖/ε
    refine ⟨a,b,?_,?_⟩
    · intro i
      have hx : 0≤‖f i-g i‖/ε := div_nonneg (norm_nonneg _) he
      refine ⟨le_add_of_nonneg_right hx,?_,?_,?_⟩
      · dsimp [a]; exact le_add_of_nonneg_right (norm_nonneg _)
      · dsimp [a]; exact le_add_of_nonneg_left (norm_nonneg _)
      · change ‖f i-g i‖≤(a i+‖f i-g i‖/ε-a i)*ε
        rw [add_sub_cancel_left]
        rw [div_mul_cancel₀ _ hp.ne']
    · calc
        _ = (∑ i, ‖f i‖) + (∑ i, ‖g i‖) + (∑ i, ‖f i-g i‖)/ε := by
          simp [b,a,Finset.sum_add_distrib,Finset.sum_div]
        _ ≤ V+D := add_le_add hv ((div_le_iff₀ hp).2 (by simpa [mul_comm] using hd))
  · have heq : ε=0 := le_antisymm (le_of_not_gt hp) he
    have hsame (i : I) : f i=g i := by
      have hi : ‖f i-g i‖≤∑ j, ‖f j-g j‖ := by
        classical
        exact Finset.single_le_sum (fun j _ => norm_nonneg (f j-g j)) (Finset.mem_univ i)
      have hz : ‖f i-g i‖=0 := le_antisymm
        (hi.trans (by simpa [heq] using hd)) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hz)
    refine ⟨a,a,?_,?_⟩
    · intro i
      refine ⟨le_rfl,?_,?_,?_⟩
      · dsimp [a]; exact le_add_of_nonneg_right (norm_nonneg _)
      · dsimp [a]; exact le_add_of_nonneg_left (norm_nonneg _)
      · simp [hsame i]
    · calc
        _ = (∑ i, ‖f i‖) + (∑ i, ‖g i‖) := by simp [a,Finset.sum_add_distrib]
        _ ≤ V+D := hv.trans (le_add_of_nonneg_right hD)
end PairedWords
end
```
Syntax caution: `Charge` is And of a≤b and Within structure; angle brackets with four flattened fields may need explicit ⟨ha,⟨h1,h2,hd⟩⟩ if elaborator doesn't recursively flatten. Rewriting x+y−x may need `add_sub_cancel_left` exact lemma name or ring. `Finset.sum_div` direction likely `← Finset.sum_div` for sum of divided terms; use `rw [←Finset.sum_div]` as needed. Source only. This is the concrete numerical interface original E/K norms already supply at fixed t, not a new purported proof of actual generated coefficient data.
