import ChargeLimit.FlatShell
import ChargeLimit.FlatRemainder

/-! Summing the three spatial faces, or any finite family of
separated contributions. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}
variable {ι : Type*} [Fintype ι] {r : ℝ}
variable {w : ι → Profile} {V : ι → Current} {a : ι → ℝ}

def sides (w : ι → Profile) (V : ι → Current) (t : ℝ) :=
  ∑ i, VacuumSign.read (w i) (V i) t

def boundary (w : ι → Profile) (V : ι → Current) (R : ℝ) :=
  trace 0 (sides (fun i => weight (w i) R) V)

lemma diff_sum (m : ℕ) (h : ℝ) (Q : ι → ℝ → ℝ) (t : ℝ) :
    Δ m h (fun u => ∑ i, Q i u) t = ∑ i, Δ m h (Q i) t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih => simp only [diff_succ,ih,Finset.sum_sub_distrib]

lemma sides_cont (b : ∀ i, Band (w i) (V i) m (a i)) : Continuous (sides w V) :=
  continuous_finsetSum _ fun i _ => (b i).continuous

theorem sides_primitive (b : ∀ i, Band (w i) (V i) m (a i)) (hh : h ∈ Ioc (0:ℝ) 1) :
    |Δ (m+1) h (trace 0 (sides w V)) 0| ≤ (∑ i, mass (w i)*a i)*h^(m+1) := by
  apply primitive_bound (sides_cont b) hh.1
  intro t ht
  unfold sides
  rw [diff_sum m h (fun i => VacuumSign.read (w i) (V i)),Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => (b i).estimate hh ht))

omit [Fintype ι] in
lemma large_band (d : ∀ i, Annular (w i) r) (e : ∀ i, Remote (V i) ρ m (a i))
    (hr : 0 < r) :
    ∀ᶠ R in atTop, ∀ i, Band (weight (w i) R) (V i) m (a i) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (ρ/r)] with R hR hρ
  exact fun i => ((d i).scaled hR).band (e i) ((div_le_iff₀ hr).mp hρ)

theorem boundary_bound (d : ∀ i, Annular (w i) r)
    (e : ∀ i, Remote (V i) ρ (2*p) (a i)) (hr : 0 < r) : SideBound p (boundary w V) := by
  refine ⟨∑ i, mass (w i)*a i,?_⟩
  filter_upwards [large_band d e hr,eventually_gt_atTop (0:ℝ)] with R hb hR
  refine ⟨trace_zero _ _,fun h hh => (sides_primitive hb hh).trans_eq ?_⟩
  congr 1
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [weight_mass _ hR]; ring

end ChargeLimit.Flat
