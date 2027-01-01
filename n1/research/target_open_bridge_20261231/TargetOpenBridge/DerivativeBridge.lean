import TargetOpenBridge.BoardBounded
import TargetExactClauses.DerivativeLaw
import TargetReconstruction.OpenInputs
import TargetReconstruction.OneSite.Difference
import TargetReconstruction.Bounds.Array
import TargetReconstruction.Bounds.Support
import TargetReconstruction.Bounds.Enlarge
import TargetReconstruction.Bounds.DiagonalBaire
import TargetReconstruction.PointsFromWords

/-!
# Continuum `LimitData.laws.derivative` Bridge (`DerivativeBridge`)

Discharges `LowerLaws.derivative` (`Deriv.IsDerivative (pointsOf W') μ v (d μ v)`) inside
`#2395`'s `OpenInputs` directly from:
1. An exact finite-lattice backward-difference operator `D : Fin 4 → X.R →ₗ[ℂ] X.R` on
   `X : RawArray p N Z` (via `TargetReconstruction.OneSite.Difference` lifted through
   `Bounds.enlargeNode`),
2. Fixed-period Banach–Steinhaus equicontinuity (`Bounds.arrayNode`, `Bounds.supportNode`,
   `Bounds.Diagonal.equicontinuous_slot`) paired with quantitative Schwartz-topology
   convergence of backward difference quotients (`TargetExactClauses.SchwartzDifference`),
3. Period-limit passage (`PeriodLimit`) and quotient compatibility `π (D μ r) = d μ (π r)`,
4. Smoothness and integral representation of `pointsOf W'` (`TargetReconstruction.pointsFromWords`),
   followed by 1D line integration by parts and the product du Bois–Reymond lemma
   (`TargetExactClauses.DerivativeLaw`).
-/

set_option autoImplicit false
noncomputable section

namespace TargetOpenBridge
open Filter Topology Set MeasureTheory Matrix Complex Paper
open TargetReconstruction TargetReconstruction.Bounds TargetReconstruction.Bounds.Diagonal
open TargetExactClauses
open scoped BigOperators SchwartzMap ContDiff ComplexConjugate

/-! ## 1. Finite-lattice raw difference operator on `RawArray` -/

/-- Exact finite-lattice forward/backward difference relation at site `0` on a `RawArray`,
asked eventually in `(m, n)` to stay compatible with dimension-truncated raw fields at
finite periods. -/
structure RawDifference {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (X : RawArray p N Z) where
  D : Fin 4 → X.R →ₗ[ℂ] X.R
  lat : ∀ μ r, ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ U : GaugeField (N m n * 2),
    X.Φ m n (D μ r) 0 U =
      ((N m n / p m : ℝ) : ℂ) •
        (stepGluino μ (X.Φ m n r 0 (stepLinks μ U)) - X.Φ m n r 0 U)

/-- `RawDifference` transfers cleanly under uniform cutoff thinning `n ↦ φ n`. -/
def RawDifference.thin {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {X : RawArray p N Z} (hD : RawDifference X) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    RawDifference (thinRawArray X φ) where
  D := hD.D
  lat μ r := (hD.lat μ r).mono fun _ hm => hφ.tendsto_atTop.eventually hm

/-! ## 2. Exact finite-lattice summation by parts for `RawArray` -/

private theorem right_neg_one : RightAngle (-1) (-1) := by
  have e : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
  exact ⟨e, e, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply, h]⟩

/-- Summation by parts for `RawArray.value`, obtained directly from `#2395`'s
`TargetReconstruction.OneSite.Difference` via `Bounds.enlargeNode`. -/
theorem rawArray_difference {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m n : ℕ)
    (hd : 0 < p m) (μ : Fin 4) (r r' : X.R)
    (hdiff : ∀ U : GaugeField (N m n * 2),
      X.Φ m n r' 0 U =
        ((N m n / p m : ℝ) : ℂ) •
          (stepGluino μ (X.Φ m n r 0 (stepLinks μ U)) - X.Φ m n r 0 U))
    (u u' : Word X.R) (f : Test) :
    X.value c β m n (u ++ (r', f) :: u') =
      X.value c β m n
        (u ++ (r, backwardDiffQuot (EuclideanSpace.single μ 1) (p m / N m n) f) :: u') := by
  obtain ⟨V, _, _, o, ev, hcov⟩ := enlargeNode p N Z X
  have hpar : ∀ v : V, ev (o.par v) = X.turn (-1, -1) • ev v :=
    hcov.rot (-1) (-1) right_neg_one
  let F : SiteFields o (N m n) :=
    { φ := (X.Φ m n).comp ev
      tame := fun v => X.tame m n (ev v)
      parity := fun v x U => by
        rw [LinearMap.comp_apply, hpar]
        exact X.parity m n (ev v) x U
      step := fun ν v x U => by
        simp only [LinearMap.comp_apply, X.step, apply_ite ev, hpar] }
  let lift : X.R → V := fun q => (hcov.onto q).choose
  have hlift : ∀ q, ev (lift q) = q := fun q => (hcov.onto q).choose_spec
  let lu : Word V := u.map fun e => (lift e.1, e.2)
  let lu' : Word V := u'.map fun e => (lift e.1, e.2)
  have hval : ∀ w : Word V,
      F.value (p m) (β m n) c w = X.value c β m n (w.map fun e => (ev e.1, e.2)) := fun w => by
    simp only [SiteFields.value, SiteFields.smeared, RawArray.value, List.map_map,
      Function.comp_def, F, LinearMap.comp_apply, hpar]
  have hf' : ∀ x : Space,
      backwardDiffQuot (EuclideanSpace.single μ 1) (p m / (N m n : ℝ)) f x =
        (((N m n : ℝ) / p m : ℝ) : ℂ) *
          (f (x - (p m / (N m n : ℝ)) • EuclideanSpace.single μ 1) - f x) := fun x => by
    rw [backwardDiffQuot_apply, inv_div]
  have hstep := TargetReconstruction.difference V o (N m n) F (p m) (β m n) c μ
    (lift r) (lift r') hd (fun U => by simp only [F, LinearMap.comp_apply, hlift]; exact hdiff U)
    lu lu' f (backwardDiffQuot (EuclideanSpace.single μ 1) (p m / (N m n : ℝ)) f) hf'
  rw [hval, hval] at hstep
  have hlu : lu.map (fun e => (ev e.1, e.2)) = u := by
    simp [lu, List.map_map, Function.comp_def, hlift]
  have hlu' : lu'.map (fun e => (ev e.1, e.2)) = u' := by
    simp [lu', List.map_map, Function.comp_def, hlift]
  simpa [List.map_append, List.map_cons, hlu, hlu', hlift] using hstep

/-! ## 3. Word-splitting and `InSpace` helpers -/

private lemma word_split {α : Type} {k : ℕ} (v : Fin k → α) (g : Fin k → Test) (i : Fin k) :
    ∃ (u u' : Word α),
      (∀ (a : α) (f : Test),
        Bounds.word (Function.update v i a) (Function.update g i f) = u ++ (a, f) :: u') := by
  let u : Word α := List.ofFn fun j : Fin i.val =>
    (v ⟨j.val, lt_trans j.isLt i.isLt⟩, g ⟨j.val, lt_trans j.isLt i.isLt⟩)
  let u' : Word α := List.ofFn fun j : Fin (k - i.val - 1) =>
    (v ⟨i.val + 1 + j.val, by omega⟩, g ⟨i.val + 1 + j.val, by omega⟩)
  refine ⟨u, u', fun a f => ?_⟩
  refine List.ext_getElem ?_ ?_
  · simp [Bounds.word, u, u']; omega
  · intro idx h1 h2
    have hidx : idx < k := by simpa [Bounds.word] using h1
    simp only [Bounds.word, List.getElem_ofFn]
    by_cases hlt : idx < i.val
    · have hne : (⟨idx, hidx⟩ : Fin k) ≠ i := fun h => hlt.ne (congrArg Fin.val h)
      rw [List.getElem_append_left (by simp [u, hlt])]
      simp [u, Function.update_of_ne hne]
    · by_cases heq : idx = i.val
      · have hfin : (⟨idx, hidx⟩ : Fin k) = i := Fin.ext heq
        rw [List.getElem_append_right (by simp [u]; omega)]
        have hzero : idx - u.length = 0 := by simp [u]; omega
        simp [hzero, hfin]
      · have hgt : i.val < idx := by omega
        have hne : (⟨idx, hidx⟩ : Fin k) ≠ i := fun h => hgt.ne' (congrArg Fin.val h)
        rw [List.getElem_append_right (by simp [u]; omega)]
        have hpos : idx - u.length = (idx - i.val - 1) + 1 := by simp [u]; omega
        simp only [hpos, List.getElem_cons_succ, u', List.getElem_ofFn, Function.update_of_ne hne]
        congr 1 <;> (congr 1; apply Fin.ext; dsimp; omega)

private lemma separate_of_onTorus {α : Type} {d : ℝ} {k : ℕ} {K : Fin k → Set Space}
    (hK : OnTorus d k K) (v : Fin k → α) {g : Fin k → Test} (hg : Fits K g) :
    Separate d (Bounds.word v g) := by
  obtain ⟨hcomp, ε, hε, hsep⟩ := hK
  refine ⟨ε, hε, ?_, ?_⟩
  · intro e he
    simp only [Bounds.word, List.mem_ofFn] at he
    obtain ⟨j, rfl⟩ := he
    exact (hcomp j).of_isClosed_subset (isClosed_tsupport _) (hg j)
  · simp only [Bounds.word, List.pairwise_iff_getElem]
    intro a b ha hb hab x hx y hy n
    simp only [List.length_ofFn] at ha hb
    simp only [List.getElem_ofFn] at hx hy
    exact hsep ⟨a, ha⟩ ⟨b, hb⟩ hab x (hg ⟨a, ha⟩ hx) y (hg ⟨b, hb⟩ hy) n

private lemma disjoined_of_inSpace {α : Type} {k : ℕ} {K : Fin k → Set Space}
    (hK : InSpace k K) (v : Fin k → α) {g : Fin k → Test} (hg : Fits K g) :
    Disjoined (Bounds.word v g) := by
  obtain ⟨hcomp, hdisj⟩ := hK
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [Bounds.word, List.mem_ofFn] at he
    obtain ⟨j, rfl⟩ := he
    exact (hcomp j).of_isClosed_subset (isClosed_tsupport _) (hg j)
  · simp only [Bounds.word, List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_ofFn] at ha hb
    simp only [List.getElem_ofFn]
    exact (hdisj ⟨a, ha⟩ ⟨b, hb⟩ hab).mono (hg ⟨a, ha⟩) (hg ⟨b, hb⟩)

/-! ## 4. Passage of `RawDifference` through cutoff limits and period limits -/

/-- Passage of an exact `RawDifference` through fixed-period cutoff limits `X.CutoffLimit`
for every product word with compact pairwise-disjoint supports. -/
theorem cutoff_limit_derivative_of_rawDifference
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {X : RawArray p N Z} (hD : RawDifference X)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hperiods : Tendsto p atTop atTop)
    {φ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ}
    (hφ : StrictMono φ) (hS : X.CutoffLimit c β φ S)
    {k : ℕ} (i : Fin k) (μ : Fin 4) (r : Fin k → X.R) (g : Fin k → Test)
    (hIn : InSpace k (fun j => tsupport (g j))) :
    ∀ᶠ m in atTop,
      S m (word (Function.update r i (hD.D μ (r i))) g) =
        -S m (word r (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) := by
  let e : Space := EuclideanSpace.single μ (1 : ℝ)
  let U : Set Space := (⋃ j ∈ Finset.univ.erase i, tsupport (g j : Space → ℂ))ᶜ
  have hU : IsOpen U :=
    (Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun j _ =>
      isClosed_tsupport (g j : Space → ℂ)).isOpen_compl
  have hK₀U : tsupport (g i : Space → ℂ) ⊆ U := by
    intro x hx hmem
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨j, hj, hxj⟩ := hmem
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mp (hIn.2 j i hlt) hxj hx
    · exact Set.disjoint_left.mp (hIn.2 i j hgt) hx hxj
  obtain ⟨Ki, δ, hKi, hgiKi, hKiU, hδ, hshift⟩ :=
    exists_compact_shift_neighborhood (hIn.1 i) hU hK₀U e
  let K : Fin k → Set Space := Function.update (fun j => tsupport (g j)) i Ki
  have hInK : InSpace k K := by
    refine ⟨fun j => ?_, fun a b hab => ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa [K] using hKi
      · simp [K, hj, hIn.1 j]
    · by_cases ha : a = i
      · subst ha
        have hb : b ≠ a := hab.ne'
        simp only [K, Function.update_self, Function.update_of_ne hb]
        refine Set.disjoint_left.mpr fun x hxi hxb => hKiU hxi ?_
        exact Set.mem_iUnion₂.mpr ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩, hxb⟩
      · by_cases hb : b = i
        · subst hb
          simp only [K, Function.update_self, Function.update_of_ne ha]
          refine Set.disjoint_right.mpr fun x hxi hxa => hKiU hxi ?_
          exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, hxa⟩
        · simp only [K, Function.update_of_ne ha, Function.update_of_ne hb]
          exact hIn.2 a b hab
  have hfits_g : Fits K g := fun j => by
    by_cases hj : j = i
    · subst hj; simpa [K] using hgiKi
    · simp [K, hj]
  have hOnTorus : ∀ᶠ m in atTop, OnTorus (p m) k K :=
    hperiods.eventually (supportNode.2.2 k K hInK)
  filter_upwards [hOnTorus, hD.lat μ (r i)] with m hmT hmLat
  have hmLat' : ∀ᶠ n in atTop, ∀ U : GaugeField (N m (φ n) * 2),
      X.Φ m (φ n) (hD.D μ (r i)) 0 U =
        ((N m (φ n) / p m : ℝ) : ℂ) •
          (stepGluino μ (X.Φ m (φ n) (r i) 0 (stepLinks μ U)) - X.Φ m (φ n) (r i) 0 U) :=
    hφ.tendsto_atTop.eventually hmLat
  let T : ℕ → Word X.R → ℂ := fun n => X.value c β m (φ n)
  have hMulti : ∀ᶠ n in atTop, Multi (T n) K :=
    Eventually.of_forall fun n => arrayNode c p N β Z X hc hp m (φ n) k K
  have hPB : PointBound T K := fun v g' hg' => by
    have hlim := hS m (word v g') (separate_of_onTorus hmT v hg')
    exact hlim.norm.isBoundedUnder_le
  obtain ⟨F, hFeq, hFval⟩ := equicontinuous_slot hMulti hPB r hfits_g i (hInK.1 i).isClosed
  let a : ℕ → ℝ := fun n => p m / (N m (φ n) : ℝ)
  have ha_pos : ∀ n, 0 < a n := fun n => div_pos (hp m) (by positivity)
  have ha_zero : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((hN m).comp hφ.tendsto_atTop)
  have ha_ne : Tendsto a atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_zero
      (Eventually.of_forall fun n => (ha_pos n).ne')
  have hq_lim : Tendsto (fun n => backwardDiffQuot e (a n) (g i)) atTop
      (𝓝 (-partialDeriv e (g i))) :=
    (tendsto_backwardDiffQuot e (g i)).comp ha_ne
  have hsmall : ∀ᶠ n in atTop, |a n| ≤ δ := by
    have hlt : ∀ᶠ n in atTop, |a n| < δ :=
      ((continuous_abs.tendsto 0).comp ha_zero).eventually (by simpa using gt_mem_nhds hδ)
    exact hlt.mono fun _ h => h.le
  have hsupp_q : ∀ᶠ n in atTop, tsupport (backwardDiffQuot e (a n) (g i) : Space → ℂ) ⊆ K i := by
    filter_upwards [hsmall] with n hsm
    have h1 : tsupport (backwardDiffQuot e (a n) (g i) : Space → ℂ) ⊆ Ki :=
      tsupport_backwardDiffQuot_subset e (a n) (g i) hgiKi
        (fun y hy => hshift y hy (a n) hsm)
    simpa [K] using h1
  have hsupp_d : tsupport ((-partialDeriv e (g i) : Test) : Space → ℂ) ⊆ K i := by
    have h1 : tsupport ((-partialDeriv e (g i) : Test) : Space → ℂ) ⊆ Ki :=
      (tsupport_neg _).subset.trans ((tsupport_partialDeriv_subset e (g i)).trans hgiKi)
    simpa [K] using h1
  let u0 : CutoffProof.supported (K i) :=
    ⟨-partialDeriv e (g i), (CutoffProof.mem_supported (hInK.1 i).isClosed _).mpr hsupp_d⟩
  have hdiff_zero : Tendsto (fun n =>
      T n (word r (Function.update g i (backwardDiffQuot e (a n) (g i)))) -
        T n (word r (Function.update g i (-partialDeriv e (g i))))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hnh := Metric.equicontinuousAt_iff_right.mp (hFeq u0) ε hε
    rw [nhds_subtype_eq_comap, eventually_comap] at hnh
    filter_upwards [hFval, hsupp_q, hq_lim.eventually hnh] with n hFn hqn hdist
    let un : CutoffProof.supported (K i) :=
      ⟨backwardDiffQuot e (a n) (g i), (CutoffProof.mem_supported (hInK.1 i).isClosed _).mpr hqn⟩
    rw [dist_zero_right, ← dist_eq_norm, ← hFn un, ← hFn u0, dist_comm]
    exact hdist un rfl n
  obtain ⟨u, u', hsplit⟩ := word_split r g i
  have hT_eq : ∀ᶠ n in atTop,
      T n (word (Function.update r i (hD.D μ (r i))) g) =
        T n (word r (Function.update g i (backwardDiffQuot e (a n) (g i)))) := by
    filter_upwards [hmLat'] with n hn
    have h1 : word (Function.update r i (hD.D μ (r i))) g = u ++ (hD.D μ (r i), g i) :: u' := by
      simpa only [Function.update_eq_self] using hsplit (hD.D μ (r i)) (g i)
    have h2 : word r (Function.update g i (backwardDiffQuot e (a n) (g i))) =
        u ++ (r i, backwardDiffQuot e (a n) (g i)) :: u' := by
      simpa only [Function.update_eq_self] using hsplit (r i) (backwardDiffQuot e (a n) (g i))
    rw [h1, h2]
    exact rawArray_difference X c β m (φ n) (hp m) μ (r i) (hD.D μ (r i)) hn u u' (g i)
  have hlim_lhs : Tendsto (fun n => T n (word (Function.update r i (hD.D μ (r i))) g))
      atTop (𝓝 (S m (word (Function.update r i (hD.D μ (r i))) g))) :=
    hS m _ (separate_of_onTorus hmT _ hfits_g)
  have hlim_rhs_neg : Tendsto (fun n => T n (word r (Function.update g i (-partialDeriv e (g i)))))
      atTop (𝓝 (S m (word r (Function.update g i (-partialDeriv e (g i)))))) :=
    hS m _ (separate_of_onTorus hmT _ (fits_update hfits_g i hsupp_d))
  have hlim_rhs_pos : Tendsto (fun n => T n (word r (Function.update g i (partialDeriv e (g i)))))
      atTop (𝓝 (S m (word r (Function.update g i (partialDeriv e (g i)))))) := by
    have hsupp_pos : tsupport (partialDeriv e (g i) : Space → ℂ) ⊆ K i := by
      have h1 : tsupport (partialDeriv e (g i) : Space → ℂ) ⊆ Ki :=
        (tsupport_partialDeriv_subset e (g i)).trans hgiKi
      simpa [K] using h1
    exact hS m _ (separate_of_onTorus hmT _ (fits_update hfits_g i hsupp_pos))
  have hneg_eq : S m (word r (Function.update g i (-partialDeriv e (g i)))) =
      -S m (word r (Function.update g i (partialDeriv e (g i)))) := by
    have hTn : ∀ n, T n (word r (Function.update g i (-partialDeriv e (g i)))) =
        -T n (word r (Function.update g i (partialDeriv e (g i)))) := fun n => by
      have hm := arrayNode c p N β Z X hc hp m (φ n) k K
      have hsupp_pos : tsupport (partialDeriv e (g i) : Space → ℂ) ⊆ K i := by
        have h1 : tsupport (partialDeriv e (g i) : Space → ℂ) ⊆ Ki :=
          (tsupport_partialDeriv_subset e (g i)).trans hgiKi
        simpa [K] using h1
      have h0supp : tsupport ((0 : Test) : Space → ℂ) ⊆ K i := by
        rw [FunLike.coe_zero, tsupport_zero]
        exact Set.empty_subset _
      have h0 : T n (Bounds.word r (Function.update g i (0 : Test))) = 0 := by
        have e0 := hm.test r g hfits_g i 1 0 0 h0supp h0supp
        rw [one_smul, add_zero, one_mul] at e0
        exact add_left_cancel (e0.symm.trans (add_zero _).symm)
      have hlin := hm.test r g hfits_g i (-1 : ℂ) (partialDeriv e (g i)) 0 hsupp_pos h0supp
      rw [neg_one_smul, add_zero] at hlin
      change T n (Bounds.word r (Function.update g i (-partialDeriv e (g i)))) =
        -1 * T n (Bounds.word r (Function.update g i (partialDeriv e (g i)))) +
          T n (Bounds.word r (Function.update g i (0 : Test))) at hlin
      rw [h0, add_zero, neg_one_mul] at hlin
      exact hlin
    exact tendsto_nhds_unique (hlim_rhs_neg.congr hTn) hlim_rhs_pos.neg
  have hsub_lim : Tendsto (fun n =>
      T n (word (Function.update r i (hD.D μ (r i))) g) -
        T n (word r (Function.update g i (-partialDeriv e (g i))))) atTop
      (𝓝 (S m (word (Function.update r i (hD.D μ (r i))) g) -
        S m (word r (Function.update g i (-partialDeriv e (g i)))))) :=
    hlim_lhs.sub hlim_rhs_neg
  have hsub_zero : Tendsto (fun n =>
      T n (word (Function.update r i (hD.D μ (r i))) g) -
        T n (word r (Function.update g i (-partialDeriv e (g i))))) atTop (𝓝 0) :=
    hdiff_zero.congr' (hT_eq.mono fun _ hn => by dsimp only; rw [← hn])
  have heq := sub_eq_zero.mp (tendsto_nhds_unique hsub_lim hsub_zero)
  rw [heq, hneg_eq]

/-- Passage of `RawDifference` through `PeriodLimit` and quotient `π` to smeared
infinite-volume product words `W'`. -/
theorem period_limit_derivative_of_rawDifference
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {X : RawArray p N Z} (hD : RawDifference X)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hperiods : Tendsto p atTop atTop)
    {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : X.R →ₗ[ℂ] V} (honto : Function.Surjective π)
    {d : Fin 4 → V →ₗ[ℂ] V} (hproj : ∀ μ r, π (hD.D μ r) = d μ (π r))
    {W' : Word V → ℂ}
    (hlim : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w)
    {k : ℕ} (i : Fin k) (μ : Fin 4) (u : Fin k → V) (g : Fin k → Test)
    (hIn : InSpace k (fun j => tsupport (g j))) :
    W' (word (Function.update u i (d μ (u i))) g) =
      -W' (word u (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) := by
  let r : Fin k → X.R := fun j => (honto (u j)).choose
  have hr : ∀ j, π (r j) = u j := fun j => (honto (u j)).choose_spec
  have hfits_g : Fits (fun j => tsupport (g j)) g := fun _ => Subset.rfl
  have hfits_dg : Fits (fun j => tsupport (g j))
      (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i))) :=
    fits_update hfits_g i (tsupport_partialDeriv_subset _ (g i))
  have hDisj1 : Disjoined (word (Function.update r i (hD.D μ (r i))) g) :=
    disjoined_of_inSpace hIn _ hfits_g
  have hDisj2 : Disjoined (word r (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) :=
    disjoined_of_inSpace hIn _ hfits_dg
  have hSm := cutoff_limit_derivative_of_rawDifference hD hc hp hN hperiods hφ hS i μ r g hIn
  have hW1 : Tendsto (fun l => S (ψ l) (word (Function.update r i (hD.D μ (r i))) g))
      atTop (𝓝 (W (word (Function.update r i (hD.D μ (r i))) g))) :=
    hW _ hDisj1
  have hW2 : Tendsto (fun l =>
      -S (ψ l) (word r (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))))
      atTop (𝓝 (-W (word r (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))))) :=
    (hW _ hDisj2).neg
  have hWeq : W (word (Function.update r i (hD.D μ (r i))) g) =
      -W (word r (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) :=
    tendsto_nhds_unique hW1 (hW2.congr' ((hψ.tendsto_atTop.eventually hSm).mono fun _ h => h.symm))
  have hmap1 : (Bounds.word (Function.update r i (hD.D μ (r i))) g).map (fun e => (π e.1, e.2)) =
      Bounds.word (Function.update u i (d μ (u i))) g := by
    simp only [Bounds.word, List.map_ofFn, Function.comp_def]
    congr 1; funext j
    by_cases hj : j = i
    · subst hj; simp [hproj, hr]
    · simp [hj, hr]
  have hmap2 : (Bounds.word r (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))).map
      (fun e => (π e.1, e.2)) =
      Bounds.word u (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i))) := by
    simp only [Bounds.word, List.map_ofFn, Function.comp_def]
    congr 1; funext j
    simp [hr]
  rw [← hmap1, ← hmap2, hlim _ hDisj1, hlim _ hDisj2, hWeq]

/-! ## 5. From smeared product words to pointwise `Deriv.IsDerivative` -/

private theorem value_word_eq {V : Type} [AddCommGroup V] [Module ℂ V]
    (G : Points V) {k : ℕ} (u : Fin k → V) (g : Fin k → Test) :
    value G (Bounds.word u g) = ∫ y : Fin k → Space, (∏ j, g j (y j)) * G k y u := by
  let a : Fin k → V × Test := fun j => (u j, g j)
  suffices ∀ w : Word V, ∀ h : w.length = k, (∀ j, w.get j = a (Fin.cast h j)) →
      value G w = ∫ y : Fin k → Space, (∏ j, (a j).2 (y j)) * G k y (fun j => (a j).1) from
    this _ List.length_ofFn (List.get_ofFn a)
  rintro w rfl he
  unfold value
  rw [show w.get = a from funext he]

private lemma hasLineDerivAt_tensor {k : ℕ} (g : Fin k → Test) (i : Fin k) (μ : Fin 4)
    (y : Fin k → Space) :
    HasLineDerivAt ℝ (Boundary.tensor g : (Fin k → Space) → ℂ)
      (Boundary.tensor (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i))) y)
      y (Deriv.step i μ) := by
  rw [HasLineDerivAt]
  let e : Space := EuclideanSpace.single μ (1 : ℝ)
  let c : ℂ := ∏ j ∈ Finset.univ.erase i, g j (y j)
  have hfun : (fun t : ℝ => (Boundary.tensor g : (Fin k → Space) → ℂ) (y + t • Deriv.step i μ)) =
      fun t : ℝ => g i (y i + t • e) * c := by
    funext t
    rw [Boundary.tensor_apply, ← update_eq_add_step]
    simpa [c] using Boundary.prod_update (fun j (z : Space) => g j z) y i (y i + t • e)
  have hgi : HasDerivAt (fun t : ℝ => g i (y i + t • e)) (partialDeriv e (g i) (y i)) 0 := by
    rw [partialDeriv_apply]
    have hline : HasDerivAt (fun t : ℝ => y i + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (y i)
    have hfd : HasFDerivAt (g i : Space → ℂ) (fderiv ℝ (g i : Space → ℂ) (y i))
        (y i + (0 : ℝ) • e) := by
      simpa using (((g i).smooth 1).differentiable one_ne_zero (y i)).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  have hmul : HasDerivAt (fun t : ℝ => g i (y i + t • e) * c)
      (partialDeriv e (g i) (y i) * c) 0 := hgi.mul_const c
  have hval : partialDeriv e (g i) (y i) * c =
      Boundary.tensor (Function.update g i (partialDeriv e (g i))) y := by
    rw [Boundary.tensor_apply]
    symm
    simpa [c] using Boundary.prod_update (fun j (f : Test) => f (y j)) g i (partialDeriv e (g i))
  rw [hfun, ← hval]
  exact hmul

/-- Product du Bois–Reymond lemma: if a continuous function on a product of open balls
around `x` integrates to `0` against every product of compactly supported Schwartz tests
in those balls, then it vanishes at `x`. -/
private theorem eq_zero_at_of_product_integral_zero {k : ℕ} {x : Fin k → Space} {r : ℝ}
    (hr : 0 < r) {h : (Fin k → Space) → ℂ}
    (hh : ContinuousOn h (Set.pi Set.univ fun j => Metric.ball (x j) r))
    (hint : ∀ g : Fin k → Test,
      (∀ j, HasCompactSupport (g j : Space → ℂ) ∧ tsupport (g j : Space → ℂ) ⊆ Metric.ball (x j) r) →
      ∫ y : Fin k → Space, (∏ j, g j (y j)) * h y = 0) :
    h x = 0 := by
  by_contra hne
  let U : Set (Fin k → Space) := Set.pi Set.univ fun j => Metric.ball (x j) r
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball
  have hxU : x ∈ U := fun j _ => Metric.mem_ball_self hr
  let c : ℂ := conj (h x)
  have hpos : 0 < (c * h x).re := by
    have hre : (c * h x).re = ‖h x‖ ^ 2 := by
      have hm : c * h x = ((‖h x‖ ^ 2 : ℝ) : ℂ) := by
        simpa [c, Complex.ofReal_pow] using Complex.conj_mul' (h x)
      rw [hm, Complex.ofReal_re]
    rw [hre]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hcont_re : ContinuousAt (fun y => (c * h y).re) x :=
    Complex.continuous_re.continuousAt.comp
      (continuousAt_const.mul (hh.continuousAt (hU.mem_nhds hxU)))
  have hnhds : {y | (c * h x).re / 2 < (c * h y).re} ∩ U ∈ 𝓝 x :=
    Filter.inter_mem (hcont_re.eventually (lt_mem_nhds (half_lt_self hpos))) (hU.mem_nhds hxU)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let ρ : ℝ := min (R / 2) (r / 2)
  have hρ : 0 < ρ := lt_min (half_pos hR) (half_pos hr)
  have hρR : ρ < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
  have hρr : ρ < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
  let χ : ∀ j : Fin k, ContDiffBump (x j) := fun j => ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let g : Fin k → Test := fun j =>
    ((χ j).hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (χ j).contDiff)
  have hg_apply : ∀ j z, g j z = ((χ j z : ℝ) : ℂ) := fun _ _ => rfl
  have hg_supp : ∀ j, HasCompactSupport (g j : Space → ℂ) ∧
      tsupport (g j : Space → ℂ) ⊆ Metric.ball (x j) r := fun j => by
    have hcs : HasCompactSupport (g j : Space → ℂ) :=
      (χ j).hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
    refine ⟨hcs, ?_⟩
    have hsub : tsupport (g j : Space → ℂ) ⊆ Metric.closedBall (x j) ρ := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro z hz
      by_contra hnot
      have h0 : χ j z = 0 :=
        (χ j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hnot))
      exact hz (by simp [hg_apply, h0])
    exact hsub.trans (Metric.closedBall_subset_ball hρr)
  have hzero : ∫ y : Fin k → Space, (∏ j, g j (y j)) * h y = 0 := hint g hg_supp
  have hprod_real : ∀ y : Fin k → Space,
      (∏ j, g j (y j)) = (((∏ j, χ j (y j)) : ℝ) : ℂ) := fun y => by
    simp [hg_apply, Complex.ofReal_prod]
  let φ : (Fin k → Space) → ℝ := fun y => (∏ j, χ j (y j)) * (c * h y).re
  have hφ_nonneg : ∀ y, 0 ≤ φ y := fun y => by
    by_cases hy : ∀ j, y j ∈ Metric.closedBall (x j) ρ
    · have hy_ball : y ∈ Metric.ball x R := by
        rw [Metric.mem_ball, dist_pi_lt_iff hR]
        intro j
        exact lt_of_le_of_lt (Metric.mem_closedBall.mp (hy j)) hρR
      have hre_pos : 0 < (c * h y).re :=
        lt_trans (half_pos hpos) (hball hy_ball).1
      exact mul_nonneg (Finset.prod_nonneg fun j _ => (χ j).nonneg) hre_pos.le
    · push Not at hy
      obtain ⟨j, hj⟩ := hy
      have h0 : χ j (y j) = 0 :=
        (χ j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hj))
      have hp0 : (∏ i, χ i (y i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
      simp [φ, hp0]
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ U
    · exact (continuous_finsetProd _ fun j _ =>
        (χ j).continuous.comp (continuous_apply j)).continuousAt.mul
        (Complex.continuous_re.continuousAt.comp
          (continuousAt_const.mul (hh.continuousAt (hU.mem_nhds hy))))
    · have hnotin : y ∉ Set.pi Set.univ fun j => Metric.closedBall (x j) ρ := fun hm =>
        hy (fun j _ => Metric.closedBall_subset_ball hρr (hm j (Set.mem_univ j)))
      have hopen : (Set.pi Set.univ fun j => Metric.closedBall (x j) ρ)ᶜ ∈ 𝓝 y :=
        (isClosed_set_pi fun _ _ => Metric.isClosed_closedBall).isOpen_compl.mem_nhds hnotin
      have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen] with z hz
        simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hz
        obtain ⟨j, hj⟩ := hz
        have h0 : χ j (z j) = 0 :=
          (χ j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hj))
        have hp0 : (∏ i, χ i (z i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
        simp [φ, hp0]
      exact continuousAt_const.congr hev.symm
  have hφ_cs : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun j => isCompact_closedBall (x j) ρ) fun y hy => ?_
    intro j _
    by_contra hnot
    have h0 : χ j (y j) = 0 :=
      (χ j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hnot))
    have hp0 : (∏ i, χ i (y i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
    exact hy (by simp [φ, hp0])
  have hφ_int : Integrable φ := hφ_cont.integrable_of_hasCompactSupport hφ_cs
  have hφ_x : 0 < φ x := by
    have h1 : ∀ j, χ j (x j) = 1 := fun j =>
      (χ j).one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hρ).le)
    simpa [φ, h1] using hpos
  have hint_pos : 0 < ∫ y, φ y :=
    (integral_pos_iff_support_of_nonneg hφ_nonneg hφ_int).mpr
      (hφ_cont.isOpen_support.measure_pos volume ⟨x, hφ_x.ne'⟩)
  have hint_zero : ∫ y, φ y = 0 := by
    have hC_int : Integrable (fun y : Fin k → Space => c * ((∏ j, g j (y j)) * h y)) := by
      have hC_cont : Continuous (fun y : Fin k → Space => c * ((∏ j, g j (y j)) * h y)) := by
        rw [continuous_iff_continuousAt]
        intro y
        by_cases hy : y ∈ U
        · exact continuousAt_const.mul
            ((continuous_finsetProd _ fun j _ =>
              (g j).continuous.comp (continuous_apply j)).continuousAt.mul
              (hh.continuousAt (hU.mem_nhds hy)))
        · have hnotin : y ∉ Set.pi Set.univ fun j => Metric.closedBall (x j) ρ := fun hm =>
            hy (fun j _ => Metric.closedBall_subset_ball hρr (hm j (Set.mem_univ j)))
          have hopen : (Set.pi Set.univ fun j => Metric.closedBall (x j) ρ)ᶜ ∈ 𝓝 y :=
            (isClosed_set_pi fun _ _ => Metric.isClosed_closedBall).isOpen_compl.mem_nhds hnotin
          have hev : (fun z : Fin k → Space => c * ((∏ j, g j (z j)) * h z)) =ᶠ[𝓝 y] fun _ => 0 := by
            filter_upwards [hopen] with z hz
            simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hz
            obtain ⟨j, hj⟩ := hz
            have h0 : χ j (z j) = 0 :=
              (χ j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hj))
            have hp0 : (∏ i, g i (z i)) = 0 := by
              rw [hprod_real, Finset.prod_eq_zero (Finset.mem_univ j) h0, Complex.ofReal_zero]
            simp [hp0]
          exact continuousAt_const.congr hev.symm
      have hC_cs : HasCompactSupport (fun y : Fin k → Space => c * ((∏ j, g j (y j)) * h y)) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_univ_pi fun j => isCompact_closedBall (x j) ρ) fun y hy => ?_
        intro j _
        by_contra hnot
        have h0 : χ j (y j) = 0 :=
          (χ j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hnot))
        have hp0 : (∏ i, g i (y i)) = 0 := by
          rw [hprod_real, Finset.prod_eq_zero (Finset.mem_univ j) h0, Complex.ofReal_zero]
        exact hy (by simp [hp0])
      exact hC_cont.integrable_of_hasCompactSupport hC_cs
    have hre_eq : φ = fun y => Complex.reCLM (c * ((∏ j, g j (y j)) * h y)) := by
      funext y
      rw [hprod_real, mul_left_comm, Complex.reCLM_apply, Complex.re_ofReal_mul]
    rw [hre_eq, ContinuousLinearMap.integral_comp_comm Complex.reCLM hC_int,
      integral_const_mul, hzero, mul_zero, map_zero]
  linarith

/-- Full pointwise `Deriv.IsDerivative` from smeared product-word derivative identities
for any smooth point function `G` representing `W'` on `Disjoined` words. -/
theorem isDerivative_of_smeared_product_words {V : Type} [AddCommGroup V] [Module ℂ V]
    {W' : Word V → ℂ} {G : Points V} {d : Fin 4 → V →ₗ[ℂ] V}
    (hsmooth : ∀ k u, ContDiffOn ℝ ∞ (fun y => G k y u) {y | Function.Injective y})
    (hval : ∀ w, Disjoined w → W' w = value G w)
    (hsmear : ∀ k (i : Fin k) (μ : Fin 4) (u : Fin k → V) (g : Fin k → Test),
      InSpace k (fun j => tsupport (g j)) →
      W' (word (Function.update u i (d μ (u i))) g) =
        -W' (word u (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i))))) :
    ∀ μ v, Deriv.IsDerivative G μ v (d μ v) := by
  intro μ v k i u x hx
  let u0 : Fin k → V := Function.update u i v
  let u1 : Fin k → V := Function.update u i (d μ v)
  have hu1 : Function.update u0 i (d μ (u0 i)) = u1 := by
    simp [u0, u1]
  -- Pick `r > 0` so that the closed balls `closedBall (x j) r` are pairwise disjoint.
  have hr_ex : ∃ r : ℝ, 0 < r ∧ ∀ a b : Fin k, a ≠ b →
      Disjoint (Metric.closedBall (x a) r) (Metric.closedBall (x b) r) := by
    let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 ≠ p.2
    rcases pairs.eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, one_pos, fun a b hab => ?_⟩
      have hmem : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      rw [hemp] at hmem
      exact False.elim (Finset.notMem_empty _ hmem)
    · let dists := pairs.image fun p => dist (x p.1) (x p.2)
      let dmin : ℝ := dists.min' (hne.image _)
      have hdmin_pos : 0 < dmin := by
        obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp (Finset.min'_mem dists (hne.image _))
        dsimp only [dmin]
        rw [← heq]
        exact dist_pos.mpr fun h => (Finset.mem_filter.mp hp).2 (hx h)
      refine ⟨dmin / 3, by positivity, fun a b hab => ?_⟩
      refine Set.disjoint_left.mpr fun z hza hzb => ?_
      have hle : dmin ≤ dist (x a) (x b) :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩)
      have htri : dist (x a) (x b) ≤ dist (x a) z + dist z (x b) := dist_triangle _ _ _
      have h1 : dist (x a) z ≤ dmin / 3 := by simpa [dist_comm] using Metric.mem_closedBall.mp hza
      have h2 : dist z (x b) ≤ dmin / 3 := Metric.mem_closedBall.mp hzb
      linarith
  obtain ⟨r, hr, hdisj_balls⟩ := hr_ex
  let U : Set (Fin k → Space) := Set.pi Set.univ fun j => Metric.ball (x j) r
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball
  have hU_inj : U ⊆ {y : Fin k → Space | Function.Injective y} := fun y hy a b hab => by
    by_contra hne
    have ha : y a ∈ Metric.closedBall (x a) r :=
      Metric.ball_subset_closedBall (hy a (Set.mem_univ a))
    have hb : y a ∈ Metric.closedBall (x b) r := by
      rw [hab]
      exact Metric.ball_subset_closedBall (hy b (Set.mem_univ b))
    exact Set.disjoint_left.mp (hdisj_balls a b hne) ha hb
  have hcd0 : ContDiffOn ℝ 1 (fun y => G k y u0) U :=
    ((hsmooth k u0).of_le (by simp)).mono hU_inj
  have hcont1 : ContinuousOn (fun y => G k y u1) U :=
    (hsmooth k u1).continuousOn.mono hU_inj
  have hfd_cont : ContinuousOn (fun y => fderiv ℝ (fun z => G k z u0) y (Deriv.step i μ)) U := by
    have hfd : ContinuousOn (fderiv ℝ (fun z => G k z u0)) U := fun y hy =>
      ((hcd0.contDiffAt (hU_open.mem_nhds hy)).continuousAt_fderiv one_ne_zero).continuousWithinAt
    exact hfd.clm_apply continuousOn_const
  -- Cut `G k · u0` smoothly on a smaller ball `B(x, r/2)` for global 1D integration by parts.
  let Uhalf : Set (Fin k → Space) := Set.pi Set.univ fun j => Metric.ball (x j) (r / 2)
  have hUhalf_sub : Uhalf ⊆ U := fun y hy j hj =>
    Metric.ball_subset_ball (half_le_self hr.le) (hy j hj)
  let χCut : ∀ j : Fin k, ContDiffBump (x j) :=
    fun j => ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
  let gCut : (Fin k → Space) → ℂ := fun y => (∏ j, ((χCut j (y j) : ℝ) : ℂ)) * G k y u0
  have hcut_eq : ∀ y ∈ Uhalf, gCut y = G k y u0 := fun y hy => by
    have h1 : ∀ j, χCut j (y j) = 1 := fun j =>
      (χCut j).one_of_mem_closedBall (Metric.ball_subset_closedBall (hy j (Set.mem_univ j)))
    simp [gCut, h1]
  have hgCut_cd : ContDiff ℝ 1 gCut := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · have hprod_cd : ContDiff ℝ 1 (fun z : Fin k → Space => ∏ j, ((χCut j (z j) : ℝ) : ℂ)) :=
        (contDiff_prod fun j _ =>
          (Complex.ofRealCLM.contDiff.comp ((χCut j).contDiff.comp (contDiff_apply ℝ Space j)))).of_le
          (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
      exact hprod_cd.contDiffAt.mul (hcd0.contDiffAt (hU_open.mem_nhds hy))
    · have hnotin : y ∉ Set.pi Set.univ fun j => Metric.closedBall (x j) (3 * r / 4) := fun hm =>
        hy (fun j _ => Metric.closedBall_subset_ball (by linarith) (hm j (Set.mem_univ j)))
      have hopen : (Set.pi Set.univ fun j => Metric.closedBall (x j) (3 * r / 4))ᶜ ∈ 𝓝 y :=
        (isClosed_set_pi fun _ _ => Metric.isClosed_closedBall).isOpen_compl.mem_nhds hnotin
      have hev : gCut =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [hopen] with z hz
        simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hz
        obtain ⟨j, hj⟩ := hz
        have h0 : χCut j (z j) = 0 :=
          (χCut j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hj))
        have hp0 : (∏ l, ((χCut l (z l) : ℝ) : ℂ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0])
        simp [gCut, hp0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hgCut_cs : HasCompactSupport gCut := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun j => isCompact_closedBall (x j) (3 * r / 4)) fun y hy => ?_
    intro j _
    by_contra hnot
    have h0 : χCut j (y j) = 0 :=
      (χCut j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hnot))
    have hp0 : (∏ l, ((χCut l (y l) : ℝ) : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0])
    exact hy (by simp [gCut, hp0])
  have hdiff_eq : fderiv ℝ (fun z => G k z u0) x (Deriv.step i μ) = G k x u1 := by
    have hzero_at_x : fderiv ℝ (fun z => G k z u0) x (Deriv.step i μ) - G k x u1 = 0 := by
      refine eq_zero_at_of_product_integral_zero (half_pos hr)
        ((hfd_cont.sub hcont1).mono hUhalf_sub) fun g hg => ?_
      have hIn_g : InSpace k (fun j => tsupport (g j)) :=
        ⟨fun j => (hg j).1, fun a b hab =>
          (hdisj_balls a b hab.ne).mono
            ((hg a).2.trans (Metric.ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall (half_le_self hr.le))))
            ((hg b).2.trans (Metric.ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall (half_le_self hr.le))))⟩
      have hsupp_g : ∀ y, (∏ j, g j (y j)) ≠ 0 → y ∈ Uhalf := fun y hy j _ => by
        have hgj : g j (y j) ≠ 0 := fun h0 => hy (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        exact (hg j).2 (subset_tsupport _ hgj)
      have hsupp_dg : ∀ y,
          (∏ j, (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i))) j (y j)) ≠ 0 →
            y ∈ Uhalf := fun y hy j _ => by
        have hgj : (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i))) j (y j) ≠ 0 :=
          fun h0 => hy (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self] at hgj
          exact (hg j).2 (tsupport_partialDeriv_subset _ (g j) (subset_tsupport _ hgj))
        · simp only [Function.update_of_ne hj] at hgj
          exact (hg j).2 (subset_tsupport _ hgj)
      have hfd_agree : ∀ y ∈ Uhalf,
          fderiv ℝ gCut y (Deriv.step i μ) = fderiv ℝ (fun z => G k z u0) y (Deriv.step i μ) := by
        intro y hy
        have hUhalf_open : IsOpen Uhalf :=
          isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball
        have hev : gCut =ᶠ[𝓝 y] fun z => G k z u0 :=
          Filter.eventually_of_mem (hUhalf_open.mem_nhds hy) hcut_eq
        rw [hev.fderiv_eq]
      have hline_gCut : ∀ y, HasLineDerivAt ℝ gCut (fderiv ℝ gCut y (Deriv.step i μ))
          y (Deriv.step i μ) := fun y => by
        rw [HasLineDerivAt]
        have hline : HasDerivAt (fun t : ℝ => y + t • Deriv.step i μ) (Deriv.step i μ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Deriv.step i μ)).const_add y
        have hfd : HasFDerivAt gCut (fderiv ℝ gCut y) (y + (0 : ℝ) • Deriv.step i μ) := by
          simpa using (hgCut_cd.differentiable one_ne_zero y).hasFDerivAt
        exact hfd.comp_hasDerivAt 0 hline
      let dg : Fin k → Test :=
        Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i))
      have hint1 : Integrable (fun y => Boundary.tensor dg y * gCut y) :=
        ((Boundary.tensor dg).continuous.mul hgCut_cd.continuous).integrable_of_hasCompactSupport
          hgCut_cs.mul_left
      have hgCut_fd_cs : HasCompactSupport (fun y => fderiv ℝ gCut y (Deriv.step i μ)) :=
        (hgCut_cs.fderiv (𝕜 := ℝ)).comp_left
          (g := fun L : (Fin k → Space) →L[ℝ] ℂ => L (Deriv.step i μ))
          (_root_.zero_apply _)
      have hint2 : Integrable (fun y => Boundary.tensor g y * fderiv ℝ gCut y (Deriv.step i μ)) :=
        ((Boundary.tensor g).continuous.mul
          ((hgCut_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
          hgCut_fd_cs.mul_left
      have hint3 : Integrable (fun y => Boundary.tensor g y * gCut y) :=
        ((Boundary.tensor g).continuous.mul hgCut_cd.continuous).integrable_of_hasCompactSupport
          hgCut_cs.mul_left
      have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
        (μ := (volume : Measure (Fin k → Space))) (B := ContinuousLinearMap.mul ℝ ℂ)
        (f := (Boundary.tensor g : (Fin k → Space) → ℂ))
        (f' := (Boundary.tensor dg : (Fin k → Space) → ℂ))
        (g := gCut) (g' := fun y => fderiv ℝ gCut y (Deriv.step i μ))
        (v := Deriv.step i μ) hint1 hint2 hint3
        (fun y _ => hasLineDerivAt_tensor g i μ y) (fun y _ => hline_gCut y)
      simp only [ContinuousLinearMap.mul_apply'] at hibp
      have hLHS : ∫ y, (∏ j, g j (y j)) * fderiv ℝ (fun z => G k z u0) y (Deriv.step i μ) =
          ∫ y, Boundary.tensor g y * fderiv ℝ gCut y (Deriv.step i μ) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Boundary.tensor_apply]
        by_cases hp0 : (∏ j, g j (y j)) = 0
        · simp [hp0]
        · rw [hfd_agree y (hsupp_g y hp0)]
      have hRHS_ibp : ∫ y, Boundary.tensor dg y * gCut y =
          ∫ y, (∏ j, dg j (y j)) * G k y u0 := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Boundary.tensor_apply]
        by_cases hp0 : (∏ j, dg j (y j)) = 0
        · simp [hp0]
        · rw [hcut_eq y (hsupp_dg y hp0)]
      have hDisj_u1 : Disjoined (Bounds.word u1 g) := disjoined_of_inSpace hIn_g u1 (fun _ => Subset.rfl)
      have hDisj_u0 : Disjoined (Bounds.word u0 dg) :=
        disjoined_of_inSpace hIn_g u0 (fits_update (fun _ => Subset.rfl) i
          (tsupport_partialDeriv_subset _ (g i)))
      have hsmear_int : ∫ y, (∏ j, g j (y j)) * G k y u1 =
          -∫ y, (∏ j, dg j (y j)) * G k y u0 := by
        rw [← value_word_eq G u1 g, ← value_word_eq G u0 dg,
          ← hval _ hDisj_u1, ← hval _ hDisj_u0, ← hu1]
        exact hsmear k i μ u0 g hIn_g
      have hint_g1 : Integrable (fun y : Fin k → Space => (∏ j, g j (y j)) * G k y u1) := by
        have hcont : Continuous (fun y : Fin k → Space => (∏ j, g j (y j)) * G k y u1) := by
          rw [continuous_iff_continuousAt]
          intro y
          by_cases hy : y ∈ U
          · exact (continuous_finsetProd _ fun j _ =>
              (g j).continuous.comp (continuous_apply j)).continuousAt.mul
              (hcont1.continuousAt (hU_open.mem_nhds hy))
          · have hnotin : y ∉ Set.pi Set.univ fun j => tsupport (g j : Space → ℂ) := fun hm =>
              hy (fun j _ => hUhalf_sub (fun l _ => (hg l).2 (hm l (Set.mem_univ l))) j (Set.mem_univ j))
            have hopen : (Set.pi Set.univ fun j => tsupport (g j : Space → ℂ))ᶜ ∈ 𝓝 y :=
              (isClosed_set_pi fun _ _ => isClosed_tsupport _).isOpen_compl.mem_nhds hnotin
            have hev : (fun z : Fin k → Space => (∏ j, g j (z j)) * G k z u1) =ᶠ[𝓝 y] fun _ => 0 := by
              filter_upwards [hopen] with z hz
              simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hz
              obtain ⟨j, hj⟩ := hz
              have h0 : g j (z j) = 0 := image_eq_zero_of_notMem_tsupport hj
              have hp0 : (∏ l, g l (z l)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
              simp [hp0]
            exact continuousAt_const.congr hev.symm
        have hcs : HasCompactSupport (fun y : Fin k → Space => (∏ j, g j (y j)) * G k y u1) := by
          refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_univ_pi fun j => (hg j).1) fun y hy => ?_
          intro j _
          by_contra hnot
          have h0 : g j (y j) = 0 := image_eq_zero_of_notMem_tsupport hnot
          have hp0 : (∏ l, g l (y l)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
          exact hy (by simp [hp0])
        exact hcont.integrable_of_hasCompactSupport hcs
      have hint_fd : Integrable (fun y : Fin k → Space =>
          (∏ j, g j (y j)) * fderiv ℝ (fun z => G k z u0) y (Deriv.step i μ)) := by
        refine hint2.congr (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Boundary.tensor_apply]
        by_cases hp0 : (∏ j, g j (y j)) = 0
        · simp [hp0]
        · rw [hfd_agree y (hsupp_g y hp0)]
      have hsub : ∫ y, (∏ j, g j (y j)) * (fderiv ℝ (fun z => G k z u0) y (Deriv.step i μ) - G k y u1) =
          (∫ y, (∏ j, g j (y j)) * fderiv ℝ (fun z => G k z u0) y (Deriv.step i μ)) -
            ∫ y, (∏ j, g j (y j)) * G k y u1 := by
        simp_rw [mul_sub]
        exact integral_sub hint_fd hint_g1
      change ∫ y, (∏ j, g j (y j)) * (fderiv ℝ (fun z => G k z u0) y (Deriv.step i μ) - G k y u1) = 0
      rw [hsub, hLHS, hibp, hRHS_ibp, hsmear_int, sub_self]
    exact sub_eq_zero.mp hzero_at_x
  have hdiff_x : DifferentiableAt ℝ (fun z => G k z u0) x :=
    (hcd0.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds (fun j _ => Metric.mem_ball_self hr))
  have hfd_x : HasFDerivAt (fun z => G k z u0) (fderiv ℝ (fun z => G k z u0) x)
      (x + (0 : ℝ) • Deriv.step i μ) := by
    simpa using hdiff_x.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x + t • Deriv.step i μ) (Deriv.step i μ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Deriv.step i μ)).const_add x
  have hfinal := hfd_x.comp_hasDerivAt 0 hline
  rw [hdiff_eq] at hfinal
  simpa [u0, u1, update_eq_add_step, Function.comp_def] using hfinal

/-! ## 6. Master bridge into `LimitData.laws.derivative` inside `#2395` `OpenInputs` -/

/-- Discharges `LowerLaws.derivative` (`Deriv.IsDerivative (pointsOf W') μ v (d μ v)`)
directly inside `#2395`'s `OpenInputs` from `RawDifference X` + `diff_proj` and the
remaining already-present `OpenInputs`/`LimitData` clauses (using `FieldsFromRaw`,
`TargetCutoffs`, `FirstFromCutoff`, `MomentumFromLower`, `PointsFromWords`, `OneSite.Difference`,
`Bounds.Diagonal.equicontinuous_slot`, and `TargetExactClauses.SchwartzDifference`). -/
theorem limitData_derivative_of_rawDifference
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {X : RawArray p N Z} (hD : RawDifference X)
    (hcutoff : IsCutoff c) (hperiod : ∀ m, 0 < p m)
    (hperiods : Tendsto p atTop atTop)
    (hcells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (hsites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hlawsS : X.Laws S)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (o : Ops V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (d : Fin 4 → V →ₗ[ℂ] V)
    (π : X.R →ₗ[ℂ] V) (honto : Function.Surjective π)
    (hkernel : ∀ (g : X.E) r, π r = 0 → π (g • r) = 0)
    (hrot : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A, B) • r) = o.rot (A, B) (π r))
    (hstar : ∀ r, π (X.θ • r) = o.star (π r))
    (hlabel : ∀ u, π (X.b u) = timed j u)
    (hfaithful : ∀ u, timed j u = 0 → X.b u = 0)
    (W' : Word V → ℂ)
    (hlimit : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w)
    (M : Submodule ℂ V) (hmom : MomentumOn W' M) (happrox : Approximated W' M)
    (hproj : ∀ μ r, π (hD.D μ r) = d μ (π r)) :
    ∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun t : ℝ => pointsOf W' k
        (Function.update x i (x i + t • EuclideanSpace.single μ 1)) (Function.update u i v))
        (pointsOf W' k x (Function.update u i (d μ v))) 0 := by
  have ss : ∀ v, o.star (o.star v) = v := fun v => by
    obtain ⟨q, rfl⟩ := honto v
    rw [← hstar, ← hstar, smul_smul, X.θ_sq, one_smul]
  have sr : ∀ A B A' B' : SL2, RightAngle A B → TargetReconstruction.IsConj B A' →
      TargetReconstruction.IsConj A B' →
      ∀ v, o.star (o.rot (A, B) v) = o.rot (A', B') (o.star v) := fun A B A' B' h e e' v => by
    obtain ⟨q, rfl⟩ := honto v
    rw [← hrot A B h, ← hstar, ← hstar, ← hrot A' B' (h.swap e e'), smul_smul, smul_smul,
      X.θ_turn A B A' B' h e e']
  let raw : RawFields o (timed j) c (fun m => p (ψ m)) (fun m n => N (ψ m) (φ n))
      (fun m n => β (ψ m) (φ n)) (fun m n => Z (ψ m) (φ n)) :=
    { R := X.R
      E := X.E
      group := X.group
      module := X.module
      mul := X.mul
      finite := X.finite
      action := X.action
      s := X.s
      semilinear := X.semilinear
      π := π
      onto := honto
      kernel := hkernel
      P := X.turn (-1, -1)
      par := hrot _ _ right_neg_one
      Φ := fun m n => X.Φ (ψ m) (φ n)
      tame := fun m n => X.tame (ψ m) (φ n)
      parity := fun m n => X.parity (ψ m) (φ n)
      step := fun m n => X.step (ψ m) (φ n)
      b := X.b
      label := hlabel
      faithful := hfaithful
      stable := X.stable
      target := fun m n => X.target (ψ m) (φ n)
      S := fun m => S (ψ m)
      cutoffs := fun m => hS (ψ m)
      rotation := fun A B hAB => ⟨X.turn (A, B), hrot A B hAB, fun m => hlawsS.rotation (ψ m) A B hAB⟩
      reflection := ⟨X.θ, hstar, fun m => hlawsS.reflection (ψ m)⟩
      many := fun A => by
        obtain ⟨C, K, j', hC⟩ := hlawsS.many A
        exact ⟨C, K, j', hψ.tendsto_atTop.eventually hC⟩ }
  obtain ⟨_, -, F, C, -, -, -, hC, ht, hR, hw⟩ :=
    fieldsFromRaw V o (timed j) c _ _ _ _ ss sr (hperiods.comp hψ.tendsto_atTop)
      (hcells.imp fun ℓ h => ⟨h.1, hψ.tendsto_atTop.eventually h.2⟩) raw
  have hP : PeriodicLaws o (fun m => p (ψ m)) C :=
    periodicLaws_of_parts
      (fun m => firstLaws_of_target targetCutoffs firstFromCutoff o (F m)
        (hperiod (ψ m)) hcutoff ((hsites (ψ m)).comp hφ.tendsto_atTop) (hC m))
      ht hR
  have hl := hw W' fun w h => (hlimit w h).symm ▸ hW w h
  have hL : WordLaws W' C := ⟨hl, momentumFromLower V o W' _ C hP hl M hmom happrox⟩
  obtain ⟨hsmooth, hval⟩ := pointsFromWords V o W' _ C hP hL
  have hsmear : ∀ k (i : Fin k) (μ : Fin 4) (u : Fin k → V) (g : Fin k → Test),
      InSpace k (fun j => tsupport (g j)) →
      W' (word (Function.update u i (d μ (u i))) g) =
        -W' (word u (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) :=
    fun k i μ u g hIn =>
      period_limit_derivative_of_rawDifference hD hcutoff hperiod hsites hperiods
        hφ hψ hS hW honto hproj hlimit i μ u g hIn
  intro μ v
  exact isDerivative_of_smeared_product_words hsmooth hval hsmear μ v

end TargetOpenBridge
