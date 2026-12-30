import SectorGap.WordChart
import SectorGap.WordInterpolation

/-!
# Descent of a converging rectangle

The periodic readings are taken on raw labels. Ordinary comparisons at
both levels come first. This makes the derivative comparison meaningful
without an assumption about the action of a derivative on the torus.
-/

noncomputable section
namespace SectorGap.Handoff
open Filter Topology GoT LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.RingSplit.FreeModel

variable {P : Programme} {X : Auxiliary P} {s : Selection P.R} {o : Ops}
  {q e : ℕ → ℕ}

structure Slice (X : Auxiliary P) (s : Selection P.R) (q e : ℕ → ℕ) where
  p : Slot X.d → Label →ₗ[ℂ] ℂ
  lim : ∀ a V, Tendsto (fun z => small X s (along q e z) a V) tails (𝓝 (p a V))

theorem slice (cv : Converges X s q e) : Nonempty (Slice X s q e) := by
  obtain ⟨p,hp⟩ := slot_limits cv
  exact ⟨p,hp⟩

namespace Slice

variable (z : Slice X s q e)

def Kills : Prop :=
  ∀ a v, (P.limit s).read v = 0 → z.p a v = 0

def Parts (o : Ops) : Prop :=
  ∀ a v μ, z.p a (o.der μ v) + z.p (a.diff μ) v = 0

variable (H : Chart X s o)

def result {n : ℕ} (T : Table n) (U : Table (n+2)) (a : Slot X.d) : Entries n → ℂ :=
  residual T U (fun g v => H.A g v) (fun μ g v => H.A (g.diff μ) v)
    (fun v => z.p a v) (fun μ v => z.p (a.diff μ) v) (fun w => z.p a w)

theorem converge (hq : StrictMono q) (he : StrictMono e)
    {n : ℕ} (T : Table n) (U : Table (n+2)) (a : Slot X.d) (j : Entries n) :
    Tendsto (fun b => readings X s T U a (along q e b) j) tails (𝓝 (z.result H T U a j)) := by
  unfold readings result
  apply residual_limit
  · exact fun g v => (H.lim g v).comp (thin hq he)
  · exact fun μ g v => (H.lim (g.diff μ) v).comp (thin hq he)
  · exact fun v => z.lim a v
  · exact fun μ v => z.lim (a.diff μ) v
  · exact fun v => z.lim a v

variable {t : ∀ n, Table n}

theorem result_iff (ht : ∀ n, Calibrated X s (t n)) :
    (∀ n a j, z.result H (t n) (t (n+2)) a j = 0) ↔ z.Kills ∧ z.Parts o := by
  have dual := fun n => (H.dual (t n)).mp (ht n)
  have zero (n : ℕ) (v : Label.dim n) (hv : readAt s n v = 0) (g : Front) :
      H.atLevel n g v = 0 := H.zero v hv g
  have ordinary (n) (a) := (dual n).extra_iff (zero n) (H.rank n) (level n (z.p a))
  have slope (n) (a : Slot X.d) (μ) (h : z.Kills) :=
    (dual n).derivative_iff (dual (n+2))
      (zero n) (H.rank n) (zero (n+2)) (H.rank (n+2)) (raiseLabel o n μ)
      (fun v hv => H.null_der μ v hv) (fun g v => H.A (g.diff μ) v)
      (fun g v => H.parts μ g v)
      (level n (z.p (a.diff μ))) (level (n+2) (z.p a))
      (fun v hv => h _ v hv) (fun v hv => h _ v hv)
  simp only [result,rows_zero]
  constructor
  · intro hz
    have h : z.Kills := by
      intro a v hv
      obtain ⟨n,hn⟩ := label_exists_dim v
      exact (ordinary n a).mp (hz n a).1 ⟨v,hn⟩ hv
    refine ⟨h,fun a v μ => ?_⟩
    obtain ⟨n,hn⟩ := label_exists_dim v
    exact (slope n a μ h).mp ((hz n a).2 μ) ⟨v,hn⟩
  · rintro ⟨h,k⟩ n a
    exact ⟨(ordinary n a).mpr fun v hv => h a v hv,
      fun μ => (slope n a μ h).mpr fun v => k a v μ⟩

end Slice

#print axioms SectorGap.Handoff.slice
#print axioms SectorGap.Handoff.Slice.converge
#print axioms SectorGap.Handoff.Slice.result_iff
end SectorGap.Handoff
