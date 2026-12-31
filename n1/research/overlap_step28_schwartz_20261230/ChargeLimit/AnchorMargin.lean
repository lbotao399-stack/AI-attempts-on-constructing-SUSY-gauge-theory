import ChargeLimit.AnchorCondition

/-! An exact stagewise test of the four non-vanishing conditions. The lower margin must stay positive on a cofinal set. Each approximating panel may be indefinite. -/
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

variable {ι : Type} {l : Filter ι} {M : ι → Word → ℂ} {δ : ℝ}

def check (m : Word → ℂ) : Fin 4 → ℂ :=
  ![atFit m (p.probe 0) ![0,1,0],atFit m (p.probe 1) ![0,0,1],atFit m (p.probe 2) 0,
    atFit m (p.probe 2) (p.basis m) - atFit m (p.probe 2) 0]

lemma check_iff : p.Signal m ↔ ∀ i, p.check m i ≠ 0 := by
  simp [Signal,Visible,check,Fin.forall_fin_succ,sub_ne_zero,and_assoc]

lemma slope_limit (hm : Screen.Wordwise l M m) (hd : p.check m 0 ≠ 0) :
    Tendsto (fun i => p.slope (M i)) l (𝓝 (p.slope m)) := by
  have hn : GNS.gram (entry m) (p.flux 0 1) (p.flux 0 1) ≠ 0 := by
    intro he
    apply hd
    change ((GNS.gram (entry m) (p.flux 0 1) (p.flux 0 1)).re:ℂ) = 0
    rw [he,Complex.zero_re,Complex.ofReal_zero]
  have ht (z y : ℂ) := hm.gram (Screen.steady (p.flux 0 1)) (Screen.steady (p.flux z y))
  exact (ht 1 0).neg.div (ht 0 1) hn

lemma check_limit (hm : Screen.Wordwise l M m) (hd : p.check m 0 ≠ 0) (j : Fin 4) :
    Tendsto (fun i => p.check (M i) j) l (𝓝 (p.check m j)) := by
  have hc (x : Fit) (a : Fin 3) := moving hm (tendsto_const_nhds (x:=x)) (p.probe a)
  fin_cases j
  · exact hc ![0,1,0] 0
  · exact hc ![0,0,1] 1
  · exact hc 0 2
  have hb : Tendsto (fun i => p.basis (M i)) l (𝓝 (p.basis m)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j
    · exact tendsto_const_nhds
    · exact p.slope_limit hm hd
    exact tendsto_const_nhds
  exact (moving hm hb (p.probe 2)).sub (hc 0 2)

def Guard (l : Filter ι) (M : ι → Word → ℂ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ s in l, ∀ i, δ ≤ ‖p.check (M s) i‖

theorem guard_iff [l.NeBot] (hm : Screen.Wordwise l M m) : p.Guard l M ↔ p.Signal m := by
  rw [p.check_iff]
  constructor
  · rintro ⟨r,hr,hg⟩ i
    have ht : Tendsto (fun j => p.check (M j) 0) l (𝓝 (p.check m 0)) :=
      moving hm (tendsto_const_nhds (x:=![0,1,0])) (p.probe 0)
    have hd : p.check m 0 ≠ 0 := norm_pos_iff.mp
      (hr.trans_le (ge_of_tendsto_of_frequently ht.norm (hg.mono fun _ ha => ha 0)))
    exact norm_pos_iff.mp (hr.trans_le (ge_of_tendsto_of_frequently
      (p.check_limit hm hd i).norm (hg.mono fun _ ha => ha i)))
  intro ha
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, r < ‖p.check m i‖ :=
    eventually_all.mpr fun i => nhdsWithin_le_nhds (gt_mem_nhds (norm_pos_iff.mpr (ha i)))
  obtain ⟨r,hr,hb⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and he).exists
  exact ⟨r,hr,(eventually_all.mpr fun i =>
    (p.check_limit hm (ha 0) i).norm.eventually (le_mem_nhds (hb i))).frequently⟩

end Port

end ChargeLimit.Stability
