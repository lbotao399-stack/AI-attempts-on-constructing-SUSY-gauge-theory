-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonRawDerivatives
import OctoberWilsonRawSites

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YangMills YM YM.Spec YM.OPE.Orbits YM.FullVolume YM.Lattice YM.Extraction
open Filter Set Metric YMReview.Acceptance
open scoped Topology ContDiff

/-- Every spatial difference word inherits the funded uniform spatial modulus
    on the large-period rows. -/
private theorem word_rows_oscillate {g : GaugeGroup} {C : Family g.core} {n : ℕ} (h : FixedBounds C) (v : Fin n → C.book.Token) (l : List (MotionIndex n))
    {f : ℕ → YM.Points n → ℂ}
    (hc : ∀ p, Cluster C .full p n (fun N => gKernel C v l N p) (f p)) : oscillation (conf n) f := by
  intro K hK hk ε hε
  obtain ⟨T,hT,hKT,hTConf⟩ := exists_compact_between hk (conf_open n) hK
  obtain ⟨r,B,hr,hB,N₀,hlip⟩ := raw_lattice_lipschitz h v l hT hTConf
  let δ := min r (ε / (B+1))
  have hδ : 0 < δ := lt_min hr (div_pos hε (by linarith))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hlip, room C.S hk] with p hp hroom x hx y hy hxy
  let q (x : YM.Points n) (N : ℕ) := address (C.S.a N) x
  have toward (x : YM.Points n) : Tendsto (fun N => tag (C.S.a N) (q x N)) atTop (𝓝 x) := chosen x
  have row (x : YM.Points n) (hx : x ∈ K) : Tendsto (fun N => gKernel C v l N p (q x N)) atTop (𝓝 (f p x)) :=
    (hc p).2 x ((no_wrap_hit C.S (hroom hx)).2 (hK hx)) (q x) id tendsto_id (toward x)
  have he : dist (f p x) (f p y) ≤ B * dist x y := by
    apply le_of_tendsto_of_tendsto ((row x hx).dist (row y hy)) (((toward x).dist (toward y)).const_mul B)
    filter_upwards [eventually_ge_atTop N₀, (toward y).eventually (mem_interior_iff_mem_nhds.mp (hKT hy)),
      ((toward x).dist (toward y)).eventually (gt_mem_nhds (hxy.trans_le (min_le_left ..)))] with N hN hY hXY
    exact hp N hN _ _ hY hXY.le
  apply he.trans_lt
  have hs := (lt_div_iff₀ (show 0 < B+1 by linarith)).mp (hxy.trans_le (min_le_right ..))
  nlinarith [dist_nonneg (x:=x) (y:=y)]

private theorem derive_congr {n : ℕ} {U : Set (YM.Points n)} (hU : IsOpen U)
    {f g : YM.Points n → ℂ} (eqn : EqOn f g U) (l : List (MotionIndex n)) : EqOn (derive f l) (derive g l) U := by
  induction l with
  | nil => exact eqn
  | cons a l ih =>
    intro x hx
    have he : derive f l =ᶠ[𝓝 x] derive g l := Filter.mem_of_superset (hU.mem_nhds hx) (fun _ hy => ih hy)
    exact congrArg (fun L : YM.Points n →L[ℝ] ℂ => L (Dir a)) (he.fderiv_eq (𝕜:=ℝ))

/-- Raw lattice differences of any fixed stencil word converge to the corresponding
    spatial derivative of the same quotient kernel, on every separated compact. -/
theorem projected_differentiated_sites {g : GaugeGroup} {hg : g.IsSimple} {C : Family g.core}
    {o : Extraction.Order} {S : Table C.book} (F : Final C o S)
    (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
    (A : Accepted hg F) (h : FixedBounds C) {n : ℕ} (v : Fin n → C.book.Token) :
    ∃ f : ℕ → YM.Points n → ℂ, (∀ p, ContDiffOn ℝ ∞ (f p) (NoHit C.S p n)) ∧
    ∀ l : List (Reach n),
      (∀ p, Cluster C .full p n (fun N => squall (C.S.a N) l
        (fun u => (wilsonFamily C).finiteMoment N p v (wrap _ ∘ u))) (derive (f p) (l.map Reach.where_))) ∧
      Meets (conf n) (fun k => derive (f (o.per k)) (l.map Reach.where_))
        (derive ((hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v)) (l.map Reach.where_)) ∧
      (∀ K : Set (YM.Points n), IsCompact K → K ⊆ conf n → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ u : Positions n, tag (C.S.a N) u ∈ K →
          dist (squall (C.S.a N) l (fun z => (wilsonFamily C).finiteMoment N (o.per k) v (wrap _ ∘ z)) u)
            (derive ((hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v)) (l.map Reach.where_) (tag (C.S.a N) u)) < ε) := by
  obtain ⟨f,hSmooth,raw,_,_,_⟩ := projected_raw_sites F Q A h v
  have inp (p) (l : List (Reach n)) : Cluster C .full p n
      (fun N => squall (C.S.a N) l (lifted C N p v)) (derive (f p) (l.map Reach.where_)) := by
    have hh := raw p l
    simp_rw [A.lattice.finite_moments] at hh
    exact hh
  have target : EqOn (fun x => S.read x v) ((hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v)) (conf n) :=
    fun x hx => (S.at_project S F.room.kernel.laws.toSymmetric (fun _ => le_rfl) hx v).symm
  refine ⟨f,hSmooth,fun l => ?_⟩
  have base := raw_rows_meet h v (fun p => (show Cluster C .full p n (fun N => lifted C N p v) (f p) from inp p [])) F.room.generic F.room.kernel.smooth
  have H := raw_derivative_rows_meet v (fun w _ hw => word_rows_oscillate h v w hw) hSmooth inp base
    (S.smooth_read F.room.kernel.smooth v) (l.map Reach.where_)
  have eqn := derive_congr (conf_open n) target (l.map Reach.where_)
  have outer : Meets (conf n) (fun k => derive (f (o.per k)) (l.map Reach.where_))
        (derive ((hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v)) (l.map Reach.where_)) := by
    refine ⟨H.continuousOn.congr (fun x hx => (eqn hx).symm),fun K hK hk ε hε => ?_⟩
    filter_upwards [H.uniform K hK hk ε hε] with k hk x hx
    exact (eqn (hK hx)) ▸ hk x hx
  refine ⟨fun p => raw p l,outer,fun K hk hK ε hε => ?_⟩
  filter_upwards [o.per.cofinal.eventually (room C.S hk),outer.uniform K hK hk _ (half_pos hε)] with k hI hO
  have hn : K ⊆ NoHit C.S (o.per k) n := fun x hx => (no_wrap_hit C.S (hI hx)).2 (hK hx)
  filter_upwards [raw_grid_uniform (raw (o.per k) l) hk hn _ (half_pos hε)] with N hN u hu
  exact (dist_triangle _ (derive (f (o.per k)) (l.map Reach.where_) (tag (C.S.a N) u)) _).trans_lt
    ((add_lt_add (hN _ hu) (hO _ hu)).trans_eq (add_halves ε))

/-- One bare representative for each physical insertion serves all finite forward,
    backward and centered differences on the same funded hierarchy. -/
theorem funded_differentiated_sites (g : GaugeGroup) (hg : g.IsSimple) (b : ℝ) (hb : 0 < b)
    (o : Extraction.Order) :
    let C := (Independent.fundedRun (GaugeGroup.coreSimple hg) hb).family
    ∃ (q : Extraction.Order) (S : Table C.book) (F : Final C (o.refine q) S)
      (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
      Accepted hg F ∧ (hierarchy F Q).Properties (o.refine q).per ∧ (hierarchy F Q).Contacts ∧
      YMReview.OPE.CommonOPE (hierarchy F Q) ∧
      ∀ (n : ℕ) (fields : Fin n → (hierarchy F Q).Tag), ∃ v : Fin n → C.book.Token,
        (hierarchy F Q).project ∘ v = fields ∧ ∀ (l : List (Reach n)) (K : Set (YM.Points n)),
          IsCompact K → K ⊆ conf n → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ u : Positions n, tag (C.S.a N) u ∈ K →
            dist (squall (C.S.a N) l (fun z => (wilsonFamily C).finiteMoment N ((o.refine q).per k) v (wrap _ ∘ z)) u)
              (derive ((hierarchy F Q).correlation none fields) (l.map Reach.where_) (tag (C.S.a N) u)) < ε := by
  let R := Independent.fundedRun (GaugeGroup.coreSimple hg) hb
  obtain ⟨_,_,orders⟩ := from_construction_run g hg b hb
  obtain ⟨q,_,S,F,Q,_,_,_,accepted,_,props,contacts,common,_⟩ := orders o
  refine ⟨q,S,F,Q,accepted,props,contacts,common,?_⟩
  intro n fields
  choose v hV using fun i => props.reconstruction.represents (fields i)
  have represents : (hierarchy F Q).project ∘ v = fields := funext hV
  obtain ⟨_,_,derivatives⟩ := projected_differentiated_sites F Q accepted (genuine R (GaugeGroup.coreSimple hg)) v
  exact ⟨v,represents,fun l => represents ▸ (derivatives l).2.2⟩

end OctoberRecovery
#print axioms OctoberRecovery.projected_differentiated_sites
#print axioms OctoberRecovery.funded_differentiated_sites
