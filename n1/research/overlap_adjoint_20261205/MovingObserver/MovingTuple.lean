import MovingSweep

/-! Joint finite sharp sums over the distinct heights at fixed degree.
No ordering or product restriction on the history-dependent coefficient. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open XuGap.PositiveHistory XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU2GWAlgebra
variable {n : ℕ} [NeZero n] (U : Config n)

open scoped Matrix.L2OpNorm
variable {Ω : Type*} [MeasurableSpace Ω] (g : Ω → Config n)

theorem tuple_step (d : ℕ) (f : (Fin (d+1) → ℝ) → ℂ) :
    ∑ w ∈ Fintype.piFinset (fun _ : Fin (d+1) => heights U), f w =
      ∑ c ∈ heights U, ∑ t ∈ Fintype.piFinset (fun _ : Fin d => heights U),
        f (Fin.cons c t) := by
  symm
  rw [← sum_product']
  refine sum_equiv (Fin.consEquiv (fun _ : Fin (d+1) => ℝ)) ?_ (fun _ _ => rfl)
  intro z
  rw [mem_product,Fintype.mem_piFinset,Fintype.mem_piFinset]
  constructor
  · rintro ⟨hc,ht⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.consEquiv_apply,Fin.cons_zero] using hc
    · simpa only [Fin.consEquiv_apply,Fin.cons_succ] using ht j
  · intro he
    exact ⟨by simpa only [Fin.consEquiv_apply,Fin.cons_zero] using he 0,
      fun i => by simpa only [Fin.consEquiv_apply,Fin.cons_succ] using he i.succ⟩

theorem measurable_tuple (hd : Measurable (fun ω => overlap (g ω)))
    (d : ℕ) (F : Ω → (Fin d → ℝ) → ℂ)
    (hF : ∀ w : Ω → Fin d → ℝ, (∀ i, Measurable fun ω => w ω i) →
      Measurable fun ω => F ω (w ω)) :
    Measurable (fun ω => ∑ w ∈ Fintype.piFinset (fun _ : Fin d => heights (g ω)), F ω w) := by
  induction d with
  | zero =>
    let z := fun i : Fin 0 => Fin.elim0 i (α := ℝ)
    have he (ω) : Fintype.piFinset (fun _ : Fin 0 => heights (g ω)) = {z} := by
      ext w
      rw [Fintype.mem_piFinset,mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _,fun _ i => Fin.elim0 i⟩
    simp only [he,sum_singleton]
    exact hF (fun _ => z) (fun i => Fin.elim0 i)
  | succ d ih =>
    simp only [tuple_step]
    apply measurable_sum g hd
    intro c hc
    apply ih
    intro w hw
    refine hF (fun ω => Fin.cons (c ω) (w ω)) ?_
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hc
    · simpa only [Fin.cons_succ] using hw j

#print axioms XuGap.MovingObserver.tuple_step
#print axioms XuGap.MovingObserver.measurable_tuple

end XuGap.MovingObserver
