import ChargeLimit.NeutralShare
import ChargeLimit.ShellTransfer

/-! The relative centered comparison at fixed probes. The two raw
coefficients can grow arbitrarily fast subject to the joint test. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Neutral
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}
open Separated (ward Slow smear radius SpaceGap series)
open Susceptibility (Window)

variable {P : Regulators} {l : Fin 1 → Paper.Field} {u v d : ℕ → ℂ} {e : Option Bool}
  {g : 𝓢(Points 2,ℂ)} {K : Set (Points 2)} {α : Fin 4} {r : Fin 2}

open LatticeWard (Auxiliary Admissible)
open Separated (centered Local)

lemma zero (h : P.Scaling) (hw : Window P) (hl : (l 0).fermionic)
    (hu : Slow P (share P l u d)) (hv : Slow P (share P l v d))
    (e : Option Bool) (α : Fin 4) (r : Fin 2) (hg : TimeOrdered g) :
    Tendsto (fun n => series P h.cutoff u v e α r l g n / d n) atTop (𝓝 0) := by
  have hb : Bornology.IsVonNBounded ℂ ({g} : Set 𝓢(Points 2,ℂ)) :=
    Bornology.isVonNBounded_singleton _
  exact (uniform h hw hl (paid h hw hu hv α) e r hg.1 hg.2 hb (by simp)).tendsto_at
    (Set.mem_singleton g)

theorem relative {J : Auxiliary P} (h : P.Scaling) (hw : Window P)
    (hj : ∀ n, Admissible (J n)) (hc : ∀ n, Local (J n)) (hl : (l 0).fermionic)
    (hu : Slow P (share P l u d)) (hv : Slow P (share P l v d))
    (e : Option Bool) (α : Fin 4) (r : Fin 2) (hg : TimeOrdered g) :
    Tendsto (fun n => centered P h.cutoff J u v e α r l g n / d n) atTop (𝓝 0) ↔
    Tendsto (fun n => Equation.series P h.cutoff J u v α r l g n / d n) atTop (𝓝 0) := by
  have hp : Separated.Allowed P e := by
    cases e with
    | none => exact Separated.ordinary P
    | some b => exact Separated.projected hw b
  have hd : Tendsto (fun n => centered P h.cutoff J u v e α r l g n / d n -
      Equation.series P h.cutoff J u v α r l g n / d n) atTop (𝓝 0) := by
    refine (zero h hw hl hu hv e α r hg).congr' ?_
    filter_upwards [Separated.compact (l:=l) h hj hc hp hg.1 hg.2] with n hn
    rw [hn u v α r g (Set.Subset.refl _),add_div,add_sub_cancel_right]
  constructor
  · intro ht
    simpa only [sub_sub_cancel,sub_zero] using ht.sub hd
  intro ht
  simpa only [sub_add_cancel,zero_add] using hd.add ht

end ChargeLimit.Neutral
