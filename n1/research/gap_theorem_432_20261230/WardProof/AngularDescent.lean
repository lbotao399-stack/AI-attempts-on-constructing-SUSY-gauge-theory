import WardDag.AngularDerivative
import WardDag.AngularDescent
import WardDag.RadialRules
import WardDag.StarDescent
import WardLib.PowerBound

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Theory PowerBound

/-- **N12 follows from N5, N7, N10.** -/
theorem WardProof.AngularDescent (h5 : Ward.RadialRules) (h7 : Ward.AngularDerivative) (h10 : Ward.StarDescent) :
    Ward.AngularDescent := by
  intro T hT N M S hN hM b hb μ P
  have ha := (h10 T hT).1
  have φd := hT.φ_dim.2
  have φ0 : T.δ 0 T.φb = 0 := (hT.chiral 0).2
  have φp : T.par T.φb = T.φb := (hT.φ_scalar _).2
  have dm {n k : ℕ} (hk : n ≤ k) {V : T.L} (h : V ∈ T.dim n) : V ∈ T.dim k := hT.dim_mono hk h
  have r5 (n m : ℕ) (hn : n + 2 ≤ N) (hm : m + 2 ≤ M) (V W : T.L) (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) :=
    h5 T hT n m N M S hn hm V hV W hW
  have E1 ν := small ((r5 7 6 (by omega) (by omega) _ _ (ha ν).1 φd).2.2 μ) P
  have E2 ν := small ((r5 6 7 (by omega) (by omega) _ _ φd (ha ν).1).2.2 μ) P
  have E3 ν := small ((r5 8 6 (by omega) (by omega) _ _ (hb.1 ν μ).1 φd).2.1 0).1 P
  have E4 ν := small ((r5 6 8 (by omega) (by omega) _ _ φd (hb.1 ν μ).1).2.1 0).1 P
  have E5 ν := small ((r5 7 7 (by omega) (by omega) _ _ (ha ν).1 (ha μ).1).2.1 0).1 P
  have E6 ν := small ((r5 7 7 (by omega) (by omega) _ _ (ha μ).1 (ha ν).1).2.1 0).1 P
  have err := (Sm.sum Finset.univ fun ν => ((((((E1 ν).add (E2 ν).neg).add (E3 ν)).add (E4 ν).neg).add
    (E5 ν)).add (E6 ν)).coef ν).neg
  obtain ⟨C, δ, r, hδ, hr, h⟩ := err
  obtain ⟨C₁, δ₁, r₁, hδ₁, hr₁, h₁⟩ := h7 T hT 7 6 N M S (by omega) (by omega) _ (ha μ).1 _ φd P
  obtain ⟨C₂, δ₂, r₂, hδ₂, hr₂, h₂⟩ := h7 T hT 6 7 N M S (by omega) (by omega) _ φd _ (ha μ).1 P
  -- choose the two derivatives as functions
  have key : Sm fun s w η =>
      (deriv (fun t => P.on (S.cAt (T.abar μ) T.φb s (arc w η t)) (S.dAt (T.abar μ) T.φb s (arc w η t))) 0 -
        ∑ ν, ((s / 2 * η ν : ℝ) : ℂ) *
          (P.on (S.cAt (T.der ν (T.abar μ)) T.φb s w) (S.dAt (T.der ν (T.abar μ)) T.φb s w) -
            P.on (S.cAt (T.abar μ) (T.der ν T.φb) s w) (S.dAt (T.abar μ) (T.der ν T.φb) s w))) :=
    ⟨C₁, δ₁, r₁, hδ₁, hr₁, fun s s0 hs w η hw hη ho => by
      obtain ⟨d, hd, e⟩ := h₁ s s0 hs w η hw hη ho; beta_reduce; rwa [hd.deriv]⟩
  have key' : Sm fun s w η =>
      (deriv (fun t => P.on (S.cAt T.φb (T.abar μ) s (arc w η t)) (S.dAt T.φb (T.abar μ) s (arc w η t))) 0 -
        ∑ ν, ((s / 2 * η ν : ℝ) : ℂ) *
          (P.on (S.cAt (T.der ν T.φb) (T.abar μ) s w) (S.dAt (T.der ν T.φb) (T.abar μ) s w) -
            P.on (S.cAt T.φb (T.der ν (T.abar μ)) s w) (S.dAt T.φb (T.der ν (T.abar μ)) s w))) :=
    ⟨C₂, δ₂, r₂, hδ₂, hr₂, fun s s0 hs w η hw hη ho => by
      obtain ⟨d, hd, e⟩ := h₂ s s0 hs w η hw hη ho; beta_reduce; rwa [hd.deriv]⟩
  obtain ⟨C', δ', r', hδ', hr', h'⟩ := (key.add key').add ⟨C, δ, r, hδ, hr, h⟩
  refine ⟨C', δ', min r' (min r₁ r₂), hδ', lt_min hr' (lt_min hr₁ hr₂), fun s s0 hs w η hw hη ho => ?_⟩
  have q := h' s s0 (hs.trans (min_le_left _ _)) w η hw hη ho
  obtain ⟨d₁, hd₁, -⟩ := h₁ s s0 (hs.trans ((min_le_right _ _).trans (min_le_left _ _))) w η hw hη ho
  obtain ⟨d₂, hd₂, -⟩ := h₂ s s0 (hs.trans ((min_le_right _ _).trans (min_le_right _ _))) w η hw hη ho
  refine ⟨d₁ + d₂, (hd₁.add hd₂).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_), ?_⟩
  · simp only [Theory.uC, Theory.uD, Probe.on, map_add, Pi.add_apply]; ring
  · beta_reduce at q
    rw [hd₁.deriv, hd₂.deriv] at q
    refine le_of_eq_of_le (congrArg _ ?_) q
    have hb' ν : T.der ν (T.abar μ) = T.der μ (T.abar ν) + T.δ 0 (b ν μ) := by
      rw [← (hb.1 ν μ).2.2]; abel
    have pa ν : T.par (T.abar ν) = -T.abar ν := (ha ν).2.1
    have qa ν : T.δ 0 (T.abar ν) = T.der ν T.φb := (ha ν).2.2
    simp only [hb', pa, qa, φ0, φp, Theory.vD, Theory.zD, Probe.on, ShortDistance.cAt, ShortDistance.dAt,
      map_add, map_sub, map_neg, map_zero, map_sum, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.zero_apply, smul_eq_mul, Fin.sum_univ_four]
    ring

end GoT
