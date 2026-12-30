import Recon.Stmt.DilationNodes
import Recon.Proof.KernelWords
import Recon.Proof.KernelInsert

/-!
# The flux around a field at `0` is a linear map of the field

`Δ u = Σ_j (β_j(u) - ω(l_j) β_∅(u)) d_j` with the words of `SeparatingWords` and the fluxes `β` of `FluxPoint`.
-/

noncomputable section

open scoped Topology SchwartzMap
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.Xi LatticeDag.RingSplit

namespace Recon.Flow.PointA

variable {T : Theory} {ω : Word T.L → ℂ}

theorem good_nil : Good ([] : Word T.L) := ⟨⟨by simp [tests], by simp [tests]⟩, by simp [tests]⟩

theorem hole_nil {F : Test} (c : HasCompactSupport F) (o : ∀ᶠ x in 𝓝 (0 : E4), F x = 1) : Hole ([] : Word T.L) F :=
  ⟨c, o, by simp [tests]⟩

/-- Beside the empty word a field has the value zero. -/
theorem nil_zero (loc : WardLabels.Local T ω) : AtZero T ω [] 0 := fun U e he => by
  have : (fun j => ω ((U, e j) :: [])) = fun _ => 0 := funext fun j => loc.single U (e j) (Regular.shrinks_cpt he j)
  rw [this]; exact tendsto_const_nhds

/-- A cutoff inside a ball around `0`. -/
theorem exists_hole {r : ℝ} (r0 : 0 < r) : ∃ F : Test, HasCompactSupport F ∧ (∀ᶠ x in 𝓝 (0 : E4), F x = 1) ∧
    tsupport F ⊆ Metric.ball (0 : E4) r := by
  obtain ⟨F, c, s, o, -⟩ := GoT.Band.exists_cutoff (isCompact_singleton (x := (0 : E4))) Metric.isOpen_ball
    (Set.singleton_subset_iff.2 (Metric.mem_ball_self r0))
  exact ⟨F, c, by simpa using o, s⟩

/-- One cutoff for finitely many words. -/
theorem common {N : ℕ} (l : Fin N → Word T.L) (h : ∀ j, Good (l j)) : ∃ r : ℝ, 0 < r ∧
    ∀ F : Test, HasCompactSupport F → (∀ᶠ x in 𝓝 (0 : E4), F x = 1) →
    tsupport F ⊆ Metric.ball (0 : E4) r → ∀ j, Hole (l j) F := by
  obtain ⟨r, r0, hr⟩ := Regular.ball_free ((List.ofFn l).flatMap tests) (by
    intro f hf
    obtain ⟨w, hw, hf⟩ := List.mem_flatMap.1 hf
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hw
    exact (h j).2 f hf)
  exact ⟨r, r0, fun F c o s j => ⟨c, o, fun f hf => Set.disjoint_left.2 fun x hx =>
    hr f (List.mem_flatMap.2 ⟨l j, (List.mem_ofFn' _ _).2 ⟨j, rfl⟩, hf⟩) x (by simpa using s hx)⟩⟩

/-- The flux beside `l` at the point `0` is `z`. -/
def Lim (T : Theory) (ω : Word T.L → ℂ) (l : Word T.L) (F : Test) (u : T.L) (z : ℂ) : Prop :=
  ∀ e : ℕ → Test, ShrinksTo 0 e → Tendsto (fun j => Fl T ω l F u (e j)) atTop (𝓝 z)

/-- `Vanish` for a word `m`, the words `l j` and the empty word. -/
theorem comb (van : Vanish) {K : Ker T.L} (cl : Clauses T K) (rep : Rep K ω) (loc : WardLabels.Local T ω) (ex : SharpRemainder T ω 6 8 14)
    (Θd : ∀ μ ν, T.Θ μ ν ∈ T.dim 8) (cons : ∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0) (tr : ∑ μ, T.Θ μ μ = 0)
    {N : ℕ} {l : Fin N → Word T.L} {a : Fin N → T.L →ₗ[ℂ] ℂ} (gl : ∀ j, Good (l j)) (al : ∀ j, AtZero T ω (l j) (a j))
    {m : Word T.L} {am : T.L →ₗ[ℂ] ℂ} (gm : Good m) (hm : AtZero T ω m am) (t : ℂ) (c : Fin N → ℂ) (ℓ : T.L →ₗ[ℂ] ℂ)
    (val : ∀ U ∈ T.dim 14, t * am U + ∑ j, c j * a j U = ℓ U) (low : ∀ U ∈ T.dim 7, ℓ U = 0)
    {F : Test} (Fm : Hole m F) (Fl' : ∀ j, Hole (l j) F) {u : T.L} (hu : u ∈ T.dim 6) (pu : T.par u = u) {bm b0 : ℂ} {b : Fin N → ℂ}
    (h1 : Lim T ω m F u bm) (h2 : ∀ j, Lim T ω (l j) F u (b j)) (h3 : Lim T ω [] F u b0) :
    t * bm + ∑ j, c j * b j = (t * ω m + ∑ j, c j * ω (l j)) * b0 := by
  let L : Fin (N + 2) → Word T.L := Fin.cons m (Fin.cons [] l)
  let C : Fin (N + 2) → ℂ := Fin.cons t (Fin.cons (-(t * ω m + ∑ j, c j * ω (l j))) c)
  have fam : Family T ω L C ℓ :=
    { good := Fin.cases gm (Fin.cases good_nil gl)
      number := by
        simp only [L, C, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, loc.rules.one]; ring
      value := by
        refine ⟨Fin.cons am (Fin.cons 0 a), Fin.cases hm (Fin.cases (nil_zero loc) al), fun U hU => ?_⟩
        rw [← val U hU]
        simp only [C, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, LinearMap.zero_apply]; ring
      low := low }
  have := van T K ω cl rep loc ex Θd cons tr _ L C ℓ fam F (Fin.cases Fm (Fin.cases (hole_nil Fm.1 Fm.2.1) Fl')) u hu pu
    (Fin.cons bm (Fin.cons b0 b)) (Fin.cases h1 (Fin.cases h3 h2))
  simp only [C, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at this
  linear_combination this

end Recon.Flow.PointA

namespace Recon.Flow

open PointA

/-- **D6.** -/
theorem pointAct (flux : FluxPoint) (free : CutFree) (van : Vanish) : PointAct := by
  intro T K ω base cl rep loc ex Θd cons tr
  obtain ⟨N, l, d, a, hl, ha, sum⟩ := Regular.separating_words Regular.point_insert T K ω base cl rep 14
  have gl (j) : Good (l j) := ⟨(hl j).1, (hl j).2.1⟩
  obtain ⟨r, r0, hr⟩ := common l gl
  obtain ⟨F₀, c0, o0, s0⟩ := exists_hole r0
  have H0 := hr F₀ c0 o0 s0
  choose β hβ using fun j => flux T K ω cl rep (l j) F₀ (gl j) (H0 j)
  obtain ⟨β₀, hβ₀⟩ := flux T K ω cl rep [] F₀ good_nil (hole_nil c0 o0)
  -- the limits do not depend on the cutoff
  have move {w : Word T.L} {F F' : Test} (g : Good w) (h : Hole w F) (h' : Hole w F') {u : T.L} (pu : T.par u = u) {z : ℂ} (k : Lim T ω w F u z) :
      Lim T ω w F' u z := fun e he => (k e he).congr' (free T ω loc cons tr w F F' g h h' u pu e he)
  let Δ : Module.End ℂ T.L := ∑ j, (β j - ω (l j) • β₀).smulRight (d j)
  have eΔ (f : T.L →ₗ[ℂ] ℂ) (u) : f (Δ u) = ∑ j, f (d j) * β j u - (∑ j, f (d j) * ω (l j)) * β₀ u := by
    simp only [Δ, LinearMap.sum_apply, map_sum, LinearMap.smulRight_apply, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have ev (f : T.L →ₗ[ℂ] ℂ) {U} (hU : U ∈ T.dim 14) : ∑ j, f (d j) * a j U = f U := by
    conv_rhs => rw [← sum U hU]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  refine ⟨Δ, fun u hu pu => ⟨?_, ?_⟩⟩
  · by_contra ne
    obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_nmem ne inferInstance
    refine f1 ?_
    have low : ∀ U ∈ T.dim 7, f U = 0 := fun U hU => by
      have : f U ∈ (T.dim 7).map f := ⟨U, hU, rfl⟩
      rwa [f2, Submodule.mem_bot] at this
    have := comb van cl rep loc ex Θd cons tr gl ha good_nil (nil_zero loc) 0 (fun j => f (d j)) f (fun U hU => by rw [ev f hU]; simp) low
      (hole_nil c0 o0) H0 hu pu (hβ₀ u) (fun j => hβ j u) (hβ₀ u)
    rw [eΔ]; linear_combination this
  · intro v h F g H e he
    obtain ⟨am, -, ham⟩ := Regular.one_of_insert Regular.point_insert cl rep [(v, h)] g.1
    obtain ⟨b, hb⟩ := flux T K ω cl rep [(v, h)] F g H
    have hm : AtZero T ω [(v, h)] (am 0) := ham 0 g.2
    -- a smaller cutoff, for all words
    obtain ⟨r', r0', hr'⟩ := common (fun _ : Fin 1 => [(v, h)]) fun _ => g
    obtain ⟨F₁, c1, o1, s1⟩ := exists_hole (lt_min r0 r0')
    have H1 := hr F₁ c1 o1 (s1.trans (Metric.ball_subset_ball (min_le_left _ _)))
    have H1' : Hole [(v, h)] F₁ := hr' F₁ c1 o1 (s1.trans (Metric.ball_subset_ball (min_le_right _ _))) 0
    have := comb van cl rep loc ex Θd cons tr gl ha g hm 1 (fun j => -am 0 (d j)) 0
      (fun U hU => by simp only [neg_mul, Finset.sum_neg_distrib, ev (am 0) hU, LinearMap.zero_apply]; ring) (fun _ _ => rfl)
      H1' H1 hu pu (move g H H1' pu (hb u))
      (fun j => move (gl j) (H0 j) (H1 j) pu (hβ j u)) (move good_nil (hole_nil c0 o0) (hole_nil c1 o1) pu (hβ₀ u))
    rw [loc.single v h (g.1.1 h (by simp [tests]))] at this
    simp only [neg_mul, Finset.sum_neg_distrib] at this
    have eq : b u = am 0 (Δ u) := by rw [eΔ]; linear_combination this
    have := (hb u e he).sub (hm (Δ u) e he)
    rwa [eq, sub_self] at this

example : FluxPoint → CutFree → Vanish → PointAct := pointAct

end Recon.Flow
