import SectorGap.Concentration
import SectorGap.Pairing
import LatticeGap.Nonfree

/-!
# The real-time Gaussian identity tested at separated Euclidean points

GaussFour concerns compact real-time smears centred separately in each
sector. The lattice supplies time-ordered Euclidean smears. Moving between
the two uses tube uniqueness, with all three pairings and their time gaps.
-/

noncomputable section

open scoped Topology InnerProductSpace
open Filter MeasureTheory Set GoT LatticeGap

namespace SectorGap

abbrev Family (L : Type) := ∀ k : ℕ, (Fin k → L) → TubeFun k

variable {T : Theory} {V : Fin 4 → T.L} {G : Family T.L}

def moment {L : Type} (g : Family L) {k : ℕ} (V : Fin k → L) (h : Tests k) :=
  probe euclid (g k V) h

/-- Four-point function followed by its six pair functions, with original
order within each pair. This definition contains no centring. -/
def seven {L : Type} (g : Family L) (V : Fin 4 → L) (h : Tests 4) : Fin 7 → ℂ :=
  ![moment g V h,
    moment g (V ∘ Pairing.uncrossed.left) (h ∘ Pairing.uncrossed.left),
    moment g (V ∘ Pairing.uncrossed.right) (h ∘ Pairing.uncrossed.right),
    moment g (V ∘ Pairing.crossing.left) (h ∘ Pairing.crossing.left),
    moment g (V ∘ Pairing.crossing.right) (h ∘ Pairing.crossing.right),
    moment g (V ∘ Pairing.nested.left) (h ∘ Pairing.nested.left),
    moment g (V ∘ Pairing.nested.right) (h ∘ Pairing.nested.right)]

theorem centre_delta (W : Wightman T) (B : T.L) (f : Test) (b : E4) :
    centred T B (delta b f) = T.field B (delta b f) := by
  have e := LatticeGap.Zero.field_mv W B b f T.Ω
  rw [LatticeGap.Zero.vac_mv W b] at e
  have m : mean T (T.field B (delta b f)) = 0 := by
    simp only [mean, delta, map_sub, LinearMap.sub_apply, Submodule.coe_sub, inner_sub_right]
    rw [← e]
    have d := (T.U.trans b).inner_map_map (T.Ω : T.H) (T.field B f T.Ω : T.H)
    rw [W.vacuum_trans b] at d
    rw [d, sub_self]
  rw [centred, m, zero_smul, sub_zero]

def pairKernel {L : Type} (P : Pairing) (G : Family L) (V : Fin 4 → L) (b : E4) : TubeFun 4 :=
  P.pair (mix b (G 2 (V ∘ P.left))) (mix b (G 2 (V ∘ P.right)))

def pairValue (P : Pairing) (T : Theory) (V : Fin 4 → T.L) (b : E4) : Tests 4 → ℂ :=
  P.pair (fun g => word T (V ∘ P.left) (delta b ∘ g))
    (fun g => word T (V ∘ P.right) (delta b ∘ g))

theorem pair_boundary (P : Pairing) (W : Wightman T)
    (c : ∀ k V, Continues T V (G k V)) (V : Fin 4 → T.L) (b : E4) :
    Boundary (pairKernel P G V b) (pairValue P T V b) :=
  P.boundary ((boundary (c _ _)).mix_boundary b) (mix_timeShift W (c _ _) b)
    ((boundary (c _ _)).mix_boundary b) (mix_timeShift W (c _ _) b)

open Pairing

theorem gauss_boundary (W : Wightman T) (ga : GaussFour T) (hv : ∀ i, V i ∈ T.dim 6)
    (b : E4) {h : Tests 4} (hh : ∀ j, HasCompactSupport (h j)) :
    word T V (delta b ∘ h) =
      pairValue uncrossed T V b h + pairValue crossing T V b h + pairValue nested T V b h := by
  have eq := ga V hv (delta b ∘ h) (fun j => delta_supp _ (hh j))
  simp only [Function.comp_apply, centre_delta W] at eq
  simp only [pairValue, pair, word, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Function.comp_apply]
  simp only [mean, mul_assoc] at eq
  exact eq

theorem pair_order {h : Tests 4} (hh : TimeOrdered h) {u : Fin 2 → Fin 4} (hu : u 0 < u 1) :
    TimeOrdered (h ∘ u) := by
  refine ⟨fun i => hh.1 _, fun i j hij => ?_⟩
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  exact hh.2 _ _ hu

theorem pair_euclid (P : Pairing) (c : ∀ k V, Continues T V (G k V)) (V : Fin 4 → T.L)
    {b : E4} (hb : b 0 = 0) {h : Tests 4} (hh : TimeOrdered h) :
    probe euclid (pairKernel P G V b) h =
      moment G (V ∘ P.left) ((delta b ∘ h) ∘ P.left) *
      moment G (V ∘ P.right) ((delta b ∘ h) ∘ P.right) := by
  unfold pairKernel
  rw [P.split_euclid, probe_mix (c _ _).1 (pair_order hh P.first) hb,
    probe_mix (c _ _).1 (pair_order hh P.second) hb]
  rfl

theorem probe_add {k : ℕ} {F G : TubeFun k} (df : DifferentiableOn ℂ F (tube k))
    (dg : DifferentiableOn ℂ G (tube k)) {h : Tests k} (hh : TimeOrdered h) :
    probe euclid (fun z => F z + G z) h = probe euclid F h + probe euclid G h := by
  simp only [probe, add_mul, integral_add (ordered_int df hh) (ordered_int dg hh)]

theorem probe_congr {k : ℕ} {F G : TubeFun k} (e : EqOn F G (tube k)) {h : Tests k}
    (hh : TimeOrdered h) : probe euclid F h = probe euclid G h := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases z : weigh h x = 0
  · simp [z]
  have hx (i) : x i ∈ tsupport (h i) :=
    subset_tsupport _ (Finset.prod_ne_zero_iff.mp z i (Finset.mem_univ i))
  change F (euclid x) * weigh h x = G (euclid x) * weigh h x
  rw [e (euclid_mem fun i j lt => hh.2 i j lt _ (hx i) _ (hx j))]

/-- A purely spatial finite difference in each argument removes all the
sector means. The conclusion is about seven *raw* Euclidean moments. -/
theorem gauss_euclid (W : Wightman T) (ga : GaussFour T)
    (c : ∀ k V, Continues T V (G k V)) (hv : ∀ i, V i ∈ T.dim 6)
    {b : E4} (hb : b 0 = 0) {h : Tests 4} (hh : TimeOrdered h) :
    defect (seven G V (delta b ∘ h)) = 0 := by
  have a := (boundary (c 4 V)).mix_boundary b
  have u := pair_boundary uncrossed W c V b
  have x := pair_boundary crossing W c V b
  have n := pair_boundary nested W c V b
  have d := (u.add x).add n
  have eq := a.unique ⟨d.diff, fun f hf => by
    rw [gauss_boundary W ga hv b hf]
    exact d.lim f hf⟩
  have e := probe_congr eq hh
  rw [probe_mix (c 4 V).1 hh hb, probe_add (u.diff.add x.diff) n.diff hh,
    probe_add u.diff x.diff hh, pair_euclid uncrossed c V hb hh, pair_euclid crossing c V hb hh,
    pair_euclid nested c V hb hh] at e
  exact sub_eq_zero.mpr e

end SectorGap

#print axioms SectorGap.gauss_euclid
