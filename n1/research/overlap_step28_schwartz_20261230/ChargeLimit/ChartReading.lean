import ChargeLimit.AngularConstruction

/-! The three Euclidean comparisons use the same kind of numerical
reading, a weighted sum over label lists at one strict configuration.
The lattice estimate needs no preselected rate or diagonal sequence
for shrinking the mollifier. -/
noncomputable section
open Paper Filter Set
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Reconstruction Reflection
variable {k : ℕ} {L : Regulators} {D : Data}

abbrev Reading (k : ℕ) := ↥(chamber k) × ((Fin k → Paper.Field) → ℂ)

def value (D : Data) (v : Reading k) := ∑ l, v.2 l * D.point l v.1.val
def averaged (D : Data) (v : Reading k) (d : ℕ) := ∑ l, v.2 l * D.sample l v.1.val d

lemma value_continuous (hd : Ordered.Regular D) : Continuous (value (k:=k) D) := by
  have hp (l : Fin k → Paper.Field) : Continuous fun v : Reading k => D.point l v.1.val := by
    have he : (fun v : Reading k => D.point l v.1.val) =
        fun v => D.extension l (euclidean v.1.val) := funext fun v => point_eq hd l v.1.property
    rw [he]
    exact (hd.provides l).1.continuousOn.comp_continuous
      (euclidean_cont.comp (continuous_subtype_val.comp continuous_fst))
      fun v => (chamber_iff _).mp v.1.property
  exact continuous_finsetSum _ fun l _ =>
    ((continuous_apply l).comp continuous_snd).mul (hp l)

lemma averaged_limit (hd : Ordered.Regular D) (v : Reading k) :
    Tendsto (averaged D v) atTop (𝓝 (value D v)) := by
  refine tendsto_finsetSum _ fun l _ => Tendsto.const_mul _ ?_
  rw [point_eq hd _ v.1.property]
  exact (hd.provides l).sample_tendsto v.1.property

lemma averaged_raw (hc : L.Converges) (v : Reading k) :
    ∀ᶠ d in atTop, Tendsto (fun n => averaged (raw L n) v d) atTop (𝓝 (averaged L.table v d)) := by
  filter_upwards [pointTest_ordered v.1.property] with d hd
  exact tendsto_finsetSum _ fun l _ => ((hc.limit l _ hd).div_const (factor l)).const_mul (v.2 l)

def Matches (L : Regulators) (v w : Reading k) : Prop :=
  ∀ r : ℕ, ∃ᶠ d in atTop, ∃ᶠ n in atTop,
    ‖averaged (raw L n) v d - averaged (raw L n) w d‖ ≤ 1 / ((r:ℝ)+1)

theorem matches_iff (hc : L.Converges) (hd : Ordered.Regular L.table) (v w : Reading k) :
    Matches L v w ↔ value L.table v = value L.table w := by
  have he := ((averaged_limit hd v).sub (averaged_limit hd w)).norm
  have hi := (averaged_raw hc v).and (averaged_raw hc w)
  constructor
  · intro h
    by_contra hn
    obtain ⟨r,hr⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    exact hr.not_ge (le_of_tendsto_of_frequently he
      (((h r).and_eventually hi).mono fun d hu =>
        le_of_tendsto_of_frequently (hu.2.1.sub hu.2.2).norm hu.1))
  intro h r
  have hp : ‖value L.table v - value L.table w‖ < 1 / ((r:ℝ)+1) := by
    rw [h,sub_self,norm_zero]
    positivity
  apply Eventually.frequently
  filter_upwards [he.eventually (gt_mem_nhds hp),hi] with d h' hu
  exact (((hu.1.sub hu.2).norm.eventually (gt_mem_nhds h')).mono fun _ hh => hh.le).frequently

end ChargeLimit.Rotation
