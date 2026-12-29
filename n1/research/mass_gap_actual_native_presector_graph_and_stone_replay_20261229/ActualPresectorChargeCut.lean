import XuGap.FourGenerators
import XuGap.RealCutoff

noncomputable section
open scoped InnerProductSpace
open Filter Topology
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H) (G:Superalgebra S.resolution.smooth)
  (r:EnergyCut (G.P 0) S.cut)
theorem actualPresectorQ_cut (i:Fin 2) {c:ℝ} (hc:0≤c)
    (u:S.resolution.smooth):
    S.cut c (G.Q i u:H)=(G.Q i (r.core hc u):H):=by
  apply ext_inner_left ℂ
  intro v
  have hb: S.cut c (G.bar i (r.core hc v):H)=(G.bar i (r.core hc v):H):=
    (G.preserve r hc (r.core_fixed hc v) i).2
  have hq: S.cut c (G.Q i (r.core hc u):H)=(G.Q i (r.core hc u):H):=
    (G.preserve r hc (r.core_fixed hc u) i).1
  calc
    _=⟪(r.core hc v:H),(G.Q i u:H)⟫_ℂ:=(r.hermitian _ hc _ _).symm
    _=⟪(G.bar i (r.core hc v):H),(u:H)⟫_ℂ:=(G.adj_bar i _ _).symm
    _=⟪(G.bar i (r.core hc v):H),(r.core hc u:H)⟫_ℂ:=by
      change _=⟪(G.bar i (r.core hc v):H),S.cut c u⟫_ℂ
      rw [←r.hermitian _ hc,hb]
    _=⟪(r.core hc v:H),(G.Q i (r.core hc u):H)⟫_ℂ:=G.adj_bar i _ _
    _=⟪v,(G.Q i (r.core hc u):H)⟫_ℂ:=by
      change ⟪S.cut c v,(G.Q i (r.core hc u):H)⟫_ℂ=_
      rw [r.hermitian _ hc,hq]
theorem actualPresectorBar_cut (i:Fin 2) {c:ℝ} (hc:0≤c)
    (u:S.resolution.smooth):
    S.cut c (G.bar i u:H)=(G.bar i (r.core hc u):H):=by
  apply ext_inner_left ℂ
  intro v
  have hb: S.cut c (G.bar i (r.core hc u):H)=(G.bar i (r.core hc u):H):=
    (G.preserve r hc (r.core_fixed hc u) i).2
  have hq: S.cut c (G.Q i (r.core hc v):H)=(G.Q i (r.core hc v):H):=
    (G.preserve r hc (r.core_fixed hc v) i).1
  calc
    _=⟪(r.core hc v:H),(G.bar i u:H)⟫_ℂ:=(r.hermitian _ hc _ _).symm
    _=⟪(G.Q i (r.core hc v):H),(u:H)⟫_ℂ:=(G.adj i _ _).symm
    _=⟪(G.Q i (r.core hc v):H),(r.core hc u:H)⟫_ℂ:=by
      change _=⟪(G.Q i (r.core hc v):H),S.cut c u⟫_ℂ
      rw [←r.hermitian _ hc,hq]
    _=⟪(r.core hc v:H),(G.bar i (r.core hc u):H)⟫_ℂ:=G.adj i _ _
    _=⟪v,(G.bar i (r.core hc u):H)⟫_ℂ:=by
      change ⟪S.cut c v,(G.bar i (r.core hc u):H)⟫_ℂ=_
      rw [r.hermitian _ hc,hb]
theorem actualPresectorGenerator_cut_action (j:Fin 4)
    (hGen:IsTranslationGenerator S j (G.P j)) (c:ℝ) (hc:0≤c) (x:H):
    (G.P j (r.core hc x):H)=S.read (momentumSymbol j c) x:=by
  apply tendsto_nhds_unique (S.cut_tendsto (G.P j (r.core hc x):H))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)] with n hn
  symm
  rw [hGen n (Nat.cast_nonneg n)]
  change S.read (momentumSymbol j n) (S.cut c x)=_
  rw [←ContinuousLinearMap.mul_apply]
  change (S.read (momentumSymbol j n)*S.read (energySymbol c)) x=_
  rw [←S.mul (momentum_bounded _ _) (energySymbol_bounded _)]
  congr 1
  congr 1
  funext p
  by_cases hp:p.1≤c
  · simp [momentumSymbol,energySymbol,hp,hp.trans hn]
  · simp [momentumSymbol,energySymbol,hp]
#print axioms XuGap.actualPresectorQ_cut
#print axioms XuGap.actualPresectorBar_cut
#print axioms XuGap.actualPresectorGenerator_cut_action
end XuGap
