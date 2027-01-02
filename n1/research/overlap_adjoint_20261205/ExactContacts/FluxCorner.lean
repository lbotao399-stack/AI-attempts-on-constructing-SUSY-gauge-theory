import ExactContacts.FluxAngle

/-!
# At most a single forward coordinate plane at each of at most n squared sites
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open XuGap.MagneticGrid Curvature
open scoped Classical

omit [NeZero n] in
theorem corner_count (n : ℕ) : (Finset.univ.filter (corner (n:=n))).card ≤ n^2 := by
  let f : Site n → Fin n × Fin n := fun x => x.2.2
  have h : Set.InjOn f ↑(Finset.univ.filter (corner (n:=n))) := by
    rintro ⟨i,j,x⟩ a ⟨k,l,y⟩ b e
    have c := (Finset.mem_filter.mp a).2
    change i.val+1=n ∧ j.val+1=n at c
    have d := (Finset.mem_filter.mp b).2
    change k.val+1=n ∧ l.val+1=n at d
    have u : i=k := Fin.ext (by omega)
    have v : j=l := Fin.ext (by omega)
    have w : x=y := e
    rw [u,v,w]
  exact (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) h).trans_eq
    (by simp [pow_two])

omit [NeZero n] in
theorem wind_other_dir (x : Site n) {i j : Fin 4} (d : i ≠ j) : wind x i j = 0 := by
  unfold wind
  split
  · exact Pi.single_eq_of_ne d.symm _
  rfl

theorem periodic_other (P : Bool) (U : Config n) (x : Site n)
    {i j : Fin 4} (a : i < j) (g : ¬(i = 0 ∧ j = 1)) :
    plaquette (periodic P U) x i j = Curvature.face P U x i j := by
  cases P
  · rfl
  have v : crossing (wind x i) (wind x j) = 1 := by
    have u : j ≠ 0 := by omega
    rcases not_and_or.mp g with t|t
    · simp [crossing,wind_other_dir x u,wind_other_dir x t]
    simp [crossing,wind_other_dir x u,wind_other_dir x t]
  change plaquette (seam U) x i j = plaquette (Magnetic.lift U) (Magnetic.embed x) i j
  rw [plaquette_conversion _ _ _ _ a.ne,v,one_mul,Marked.square_eq]

end ExactContacts.Fluctuation
