import ChargeLimit.AnchorCompact
import ChargeLimit.AnchorCalibration
import ChargeLimit.AnchorCircle

/-! Three fixed entries plus one further clause. Every accuracy, stage and further clause may use an independent rational trial. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Realization
variable {T : QuantumTheory} {B : TestFamily} {m m' : Word → ℂ}

namespace Port
variable (p : Port B) (W : SectorBase T) (V : Kinematics T)

variable {ι : Type} {l : Filter ι} {M : ι → Word → ℂ}

def entries (c : Clause B) : Fin 4 → Clause B := Fin.cons c p.probe

def errors (c : Clause B) (m : Word → ℂ) (x : Fit) : Fin 4 → ℂ :=
  fun j => atFit m (p.entries c j) x

def Trials (l : Filter ι) (M : ι → Word → ℂ) :=
  ∀ c : Clause B, ∀ ε : ℝ, 0 < ε → ∃ᶠ i in l, ∃ q : RationalFit,
    ‖p.errors c (M i) (rationalFit q)‖ < ε

lemma trials_of_zero [l.NeBot] (hm : Screen.Wordwise l M m)
    (hu : ∀ c : Clause B, atFit m c u = 0) : p.Trials l M := by
  intro c ε hε
  have hc : Continuous (p.errors c m) := continuous_pi fun i => continuous_read _ _
  have hz : p.errors c m u = 0 := funext fun j => hu _
  obtain ⟨q,hq⟩ := rational_dense.exists_mem_open
    (isOpen_lt hc.norm (continuous_const (y:=ε)))
    ⟨u,by change ‖p.errors c m u‖ < ε; rw [hz,norm_zero]; exact hε⟩
  have ht : Tendsto (fun i => p.errors c (M i) (rationalFit q)) l
      (𝓝 (p.errors c m (rationalFit q))) :=
    tendsto_pi_nhds.mpr fun j => moving hm tendsto_const_nhds _
  exact (ht.norm.eventually (gt_mem_nhds hq)).frequently.mono fun _ h => ⟨q,h⟩

lemma choose_filter (ht : p.Trials l M) (c : Clause B) :
    ∃ g : Filter (ι × RationalFit), g.NeBot ∧ Tendsto Prod.fst g l ∧
      Tendsto (fun a => p.errors c (M a.1) (rationalFit a.2)) g (𝓝 0) := by
  let F := fun a : ι × RationalFit => p.errors c (M a.1) (rationalFit a.2)
  refine ⟨comap Prod.fst l ⊓ comap F (𝓝 0),?_,tendsto_iff_comap.mpr inf_le_left,
    tendsto_iff_comap.mpr inf_le_right⟩
  apply inf_neBot_iff.mpr
  intro s hs t ht'
  obtain ⟨a,ha,has⟩ := mem_comap.mp hs
  obtain ⟨b,hb,hbt⟩ := mem_comap.mp ht'
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hb
  obtain ⟨i,hi,q,hq⟩ := frequently_iff.mp (ht c ε hε) ha
  refine ⟨(i,q),has hi,hbt (he ?_)⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact hq

lemma one_more (hl : LocalMoments m) (hs : p.Signal (Screen.clip m))
    (hm : Screen.Wordwise l M (Screen.clip m)) (ht : p.Trials l M) (c : Clause B) :
    ∃ u : Fit, p.Solves m u ∧ atFit m c u = 0 := by
  obtain ⟨g,_,hg,he⟩ := p.choose_filter ht c
  have hv : Screen.Wordwise g (fun a => M a.1) (Screen.clip m) := fun b => (hm b).comp hg
  have hp (j : Fin 3) : Tendsto (fun a => atFit (M a.1) (p.probe j) (rationalFit a.2)) g (𝓝 0) :=
    tendsto_pi_nhds.mp he j.succ
  obtain ⟨u,hu,k,_,hk,hx⟩ := p.compact (fun _ => p.no_escape hl hs) hv hp
  refine ⟨u,(p.solves_congr (Screen.clip_eq _)).mp hu,?_⟩
  have hz : Tendsto (fun a => atFit (M a.1) c (rationalFit a.2)) g (𝓝 0) :=
    tendsto_pi_nhds.mp he 0
  have hh := tendsto_nhds_unique (moving (fun b => (hv b).mono_left hk) hx c) (hz.mono_left hk)
  exact (read_congr (Screen.clip_eq m) c (u 0) (u 1) (u 2)).symm.trans hh

theorem solution (hl : LocalMoments m) (hs : p.Signal (Screen.clip m))
    (hm : Screen.Wordwise l M (Screen.clip m)) (ht : p.Trials l M) :
    ∃ u : Fit, ∀ c : Clause B, atFit m c u = 0 := by
  have ha := (p.signal_congr (Screen.clip_eq m)).mp hs
  obtain ⟨u,hu,_⟩ := p.one_more hl hs hm ht none
  refine ⟨u,fun c => ?_⟩
  obtain ⟨x,hx,h⟩ := p.one_more hl hs hm ht c
  obtain ⟨t,ht',rfl⟩ := p.phase hl ha hu hx
  exact (phase_zero hl ht' c u).mp h

end Port

end ChargeLimit.Stability
