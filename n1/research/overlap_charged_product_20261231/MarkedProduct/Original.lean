import MarkedProduct.AtLimit

/-! Keep the actual cutoff and period indices in the selected family. A separate fixed-layer convergence theorem for each j suffices. -/

noncomputable section

open Filter Topology Set Function
open MeasureTheory
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning ChargedWave

namespace MarkedProduct

variable {tr : Trajectory} {R : Renormalization tr} {n : Names}

def Layers (s : Selection R) (r : Rates) (v : ℕ → ℝ) : Prop :=
  ∃ (c β : ℕ → ℕ → ℕ → ℝ) (p : ℕ → ℕ → ℝ),
    (∀ q, ∀ᶠ i in atTop, ∀ᶠ N in atTop, Inputs r (c (s.p i) (s.c N)) (β (s.p i) (s.c N)) q (s.c N)) ∧
    (∀ j, ∀ᶠ i in atTop, Tendsto (fun N => c (s.p i) (s.c N) j) atTop (𝓝 (p i j))) ∧
    (∀ j, Tendsto (fun i => p i j) atTop (𝓝 (v j)))

theorem layer_limit {s : Selection R} {r : Rates} {v : ℕ → ℝ}
    (z : Layers s r v) (q : ℕ) : first v q ∈ closure (PriceSet r q) := by
  obtain ⟨c,β,p,t,y,w⟩ := z
  refine isClosed_closure.mem_of_tendsto
    (finite_factors (v := p) (fun j _ => w j)) ?_
  have e := eventually_all.mpr fun j : Fin q => y j
  filter_upwards [t q,e] with i h k
  exact prefix_limit (N := s.c) (v := fun N => c (s.p i) (s.c N))
    (β := fun N => β (s.p i) (s.c N)) h (finite_factors (fun j hj => k ⟨j,hj⟩))

def Family (s : Selection R) (n : Names) (f g : Test) (I : ℝ) : Prop :=
  ∃ (r : Rates) (a h mesh : ℝ) (e : Fin 6 → ℂ) (v : ℕ → ℝ)
    (M T : ℕ → (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ))
    (F : ℕ → (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) →ₗ[ℂ] ℂ),
    0 < a ∧ 0 < h ∧ 0 < mesh ∧ e ≠ 0 ∧
    (∀ j, (r.L:ℂ)^3 • M j e = (v j:ℂ) • e) ∧
    (∀ j, T j (M j e) = e) ∧ Layers s r v ∧
    (∀ᶠ m in atTop, Identity r a h e T F (observe s.S (total n) (total n) f g h) m) ∧
    Tendsto (error r a h mesh I e F) atTop (𝓝 0)

def Source (P : Programme) (n : Names) : Prop :=
  ∀ s, EnergyZero (P.limit s).T →
    ∃ f g : Test, TimeOrdered ![f,g] ∧
      (∀ x ∈ tsupport f, ‖x‖ < 1) ∧ (∀ x ∈ tsupport g, ‖x‖ < 1) ∧
      ∃ I : ℝ, 0 < I ∧ profileValue f g = I ∧ Family s n f g I

theorem from_layers {P : Programme} (v : Source P n) : SelectionTest P n := by
  intro s e
  obtain ⟨f,g,o,_,_,I,p,_,r,a,h,mesh,b,u,M,T,F,pa,ph,pm,_,act,left,pr,eqn,free⟩ := v s e
  let d : Fixed r a h mesh I b u M T F (observe s.S (total n) (total n) f g h) :=
    ⟨act,left,layer_limit pr,eqn,relative_of_tendsto p free⟩
  refine ⟨f,g,o,r,a,h,_,_,pa,ph,?_,selected pa ph pm p d⟩
  have := ChargedWave.coeff_pos pa pm p
  positivity

theorem on_source {P : Programme} (v : Source P n) : Pair P n :=
  pair_of_selected (from_layers v)

end MarkedProduct

#print axioms MarkedProduct.layer_limit
#print axioms MarkedProduct.from_layers
#print axioms MarkedProduct.on_source
