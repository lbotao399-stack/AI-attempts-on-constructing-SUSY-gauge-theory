import SectorGap.WordCover
import Mathlib.Analysis.Complex.Convex

/-!
# A finite family of affine disks with variable coefficients

The coefficients on the lattice may depend on the finite family and
both lattice indices. Only their size at one fixed scale is controlled.
The closed projection is used twice, first with a positive tolerance,
then as the tolerance goes to zero.
-/

noncomputable section
namespace SectorGap.Fit
open Filter Topology Metric Handoff

abbrev Coeff (d : ℕ) := Fin d → ℂ
abbrev Row (d : ℕ) := ℂ × Coeff d

variable {I : Type*} {d : ℕ}

def predict (w : Row d) (c : Coeff d) : ℂ := ∑ k, w.2 k * c k

def error (w : Row d) (c : Coeff d) : ℝ := ‖w.1 - predict w c‖

theorem error_cont {Y : Type*} [TopologicalSpace Y] {w : Y → Row d} {c : Y → Coeff d}
    (hw : Continuous w) (hc : Continuous c) : Continuous (fun y => error (w y) (c y)) := by
  apply Continuous.norm
  exact hw.fst.sub (continuous_finset_sum _ fun k _ =>
    ((continuous_apply k).comp hw.snd).mul ((continuous_apply k).comp hc))

theorem closed_witness {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    {s : Set B} (hs : IsCompact s) (ok : Y → B → Prop)
    (h : IsClosed {v : Y × B | ok v.1 v.2}) :
    IsClosed {y | ∃ c ∈ s, ok y c} := by
  haveI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let u : Set (Y × s) := {p | ok p.1 p.2}
  have hu : IsClosed u :=
    h.preimage (show Continuous (fun p : Y × s => (p.1,(p.2 : B))) from
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have eq : {y | ∃ c ∈ s, ok y c} = Prod.fst '' u := by
    ext y
    exact ⟨fun ⟨c,hs',hc⟩ => ⟨(y,⟨c,hs'⟩),hc,rfl⟩,
      fun ⟨p,hp,e⟩ => e ▸ ⟨p.2,p.2.2,hp⟩⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace u hu

def possible (R : ℝ) (cost : I → ℝ) (F : Finset I) (w : I → Row d) (ε : ℝ) : Prop :=
  ∃ c ∈ closedBall (0 : Coeff d) R, ∀ i ∈ F, error (w i) c ≤ cost i + ε

theorem possible_closed (R : ℝ) (cost : I → ℝ) (F : Finset I) :
    IsClosed {p : (I → Row d) × ℝ | possible R cost F p.1 p.2} := by
  apply closed_witness (isCompact_closedBall (0 : Coeff d) R)
    (fun p : (I → Row d) × ℝ => fun c => ∀ i ∈ F, error (p.1 i) c ≤ cost i + p.2)
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro _
  exact isClosed_le (error_cont ((continuous_apply i).comp continuous_fst.fst) continuous_snd)
    (continuous_const.add continuous_fst.snd)

theorem hit {p : stage → Prop} (h : Window.Cover fun i N => p (i,N)) : ∃ᶠ a in tails, p a := by
  intro bad
  have b := tails_iff.mp bad
  obtain ⟨i,hi,bi⟩ := ((h.recurrent id id strictMono_id strictMono_id).and_eventually b).exists
  exact hi bi

theorem closed_limit {Y : Type*} [TopologicalSpace Y] (p : Y → ℝ → Prop)
    (close : IsClosed {v : Y × ℝ | p v.1 v.2})
    {w : stage → Y} {w₀ : Y} (hw : Tendsto w tails (𝓝 w₀))
    (h : ∀ ε > 0, Window.Cover fun i N => p (w (i,N)) ε) : p w₀ 0 := by
  have fixed (ε : ℝ) (hε : 0 < ε) : p w₀ ε := by
    have cv : Tendsto (fun a => (w a,ε)) tails (𝓝 (w₀,ε)) :=
      hw.prodMk_nhds tendsto_const_nhds
    exact close.mem_of_frequently_of_tendsto (x := (w₀,ε))
      (b := tails) (f := fun a => (w a,ε))
      (hit (p := fun a => p (w a) ε) (h ε hε)) cv
  have t : Tendsto (fun ε : ℝ => (w₀,ε)) (𝓝[>] 0) (𝓝 (w₀,0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact close.mem_of_tendsto (f := fun ε => (w₀,ε)) (x := (w₀,0))
    (b := 𝓝[>] (0 : ℝ)) t (eventually_mem_nhdsWithin.mono fun ε hε => fixed ε hε)

theorem possible_limit (R : ℝ) (cost : I → ℝ) (F : Finset I)
    {w : stage → I → Row d} {w₀ : I → Row d} (hw : Tendsto w tails (𝓝 w₀)) :
    (∀ ε > 0, Window.Cover fun i N => possible R cost F (w (i,N)) ε) ↔
    possible R cost F w₀ 0 := by
  constructor
  · exact closed_limit (possible R cost F) (possible_closed R cost F) hw
  · rintro ⟨c,hc,good⟩ ε hε
    apply Window.cover_of_eventual
    apply (tails_iff (p := fun a => possible R cost F (w a) ε)).mp
    have all : ∀ᶠ a in tails, ∀ i ∈ F, error (w a i) c ≤ cost i + ε := by
      apply (eventually_all_finset F).mpr
      intro i hi
      have sub : error (w₀ i) c < cost i + ε :=
        lt_of_le_of_lt (good i hi) (add_lt_add_left hε _)
      have lim := ((error_cont (c := fun _ => c) (w := fun u : I → Row d => u i) (continuous_apply i) continuous_const).tendsto w₀).comp hw
      exact (lim.eventually_lt_const sub).mono fun _ b => b.le
    exact all.mono fun a ha => ⟨c,hc,ha⟩

#print axioms SectorGap.Fit.error_cont
#print axioms SectorGap.Fit.closed_witness
#print axioms SectorGap.Fit.possible_closed
#print axioms SectorGap.Fit.hit
#print axioms SectorGap.Fit.closed_limit
#print axioms SectorGap.Fit.possible_limit
end SectorGap.Fit
