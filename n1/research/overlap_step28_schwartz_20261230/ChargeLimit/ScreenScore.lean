import ChargeLimit.ScreenBook
import ChargeLimit.ScreenEquations
import ChargeLimit.IntrinsicTotal

/-! Bound each real residual by a continuous nonnegative function and use one geometrically weighted subtotal for the clock and all selected vacuum equations. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Ordered Physical LatticeWard GNS
variable {L : Regulators} {B : TestFamily} {D E : Data}
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}

open Intrinsic (mass mass_pos subtotal subtotal_limit share share_bound share_limits series)
variable {p : Triple} {ι : Type} {l : Filter ι} {P : ι → Triple} {M : ι → Word → ℂ}

def library (B : TestFamily) : ℕ → Task B := (exists_surjective_nat (Task B)).choose

theorem covers (B : TestFamily) : Function.Surjective (library B) :=
  (exists_surjective_nat (Task B)).choose_spec

def test (B : TestFamily) (m : Word → ℂ) (p : Triple) (j : ℕ) : ℂ :=
  number m p (library B j)

def cost (B : TestFamily) (m : Word → ℂ) (p : Triple) : ℝ :=
  mass (test B m p) (fun _ => 0)

def partialCost (B : TestFamily) (m : Word → ℂ) (p : Triple) (n : ℕ) : ℝ :=
  subtotal n (fun j => share (test B m p j) 0)

theorem cost_zero (B : TestFamily) :
    cost B m p = 0 ↔ ∀ q : Task B, number m p q = 0 := by
  constructor
  · intro h q
    obtain ⟨j,rfl⟩ := covers B q
    by_contra hn
    have hn' : test B m p j ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    exact (mass_pos (a:=test B m p) ⟨j,hn'⟩ (fun _ => 0)).ne' h
  intro h
  simp [cost,mass,series,test,h,share]

theorem cost_iff (hb : BoundedLimit L) (hp : 0 < p.2.2) :
    cost B L.table.moment p = 0 ↔ WardLimit B L p.1 p.2.1 (p.2.2:ℂ) :=
  (cost_zero B).trans (rows_iff hb hp)

lemma number_limit (hm : Wordwise l M m) (hp : Tendsto P l (𝓝 p)) (q : Task B) :
    Tendsto (fun i => number (M i) (P i) q) l (𝓝 (number m p q)) := by
  cases q with
  | none => exact clock_limit hm hp.fst_nhds hp.snd_nhds.fst_nhds
  | some i =>
    exact error_limit hm hp.fst_nhds hp.snd_nhds.fst_nhds
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hp.snd_nhds.snd_nhds) i.val.1 i.val.2.1 i.val.2.2

theorem cost_limit (B : TestFamily) (hm : Wordwise l M m) (hp : Tendsto P l (𝓝 p))
    {n : ι → ℕ} (hn : Tendsto n l atTop) :
    Tendsto (fun i => partialCost B (M i) (P i) (n i)) l (𝓝 (cost B m p)) := by
  apply subtotal_limit hn (fun _ _ => share_bound _ _)
  intro j
  exact (share_limits (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (number_limit hm hp (library B j))) tendsto_const_nhds).1

end ChargeLimit.Screen
