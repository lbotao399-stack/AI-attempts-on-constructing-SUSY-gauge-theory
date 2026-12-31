import SectorGap.HeatLimit
import SectorGap.PointVariance

/-!
# The reflection-height limit at one pair of points

We compare returned *numbers* in the mixture. No measurable field of
Hilbert-space vectors, heat operators or spectral measures is needed.
-/

noncomputable section
open scoped ComplexConjugate InnerProductSpace Topology
open MeasureTheory Filter Complex GoT LatticeGap LatticeDag.FieldNodes Recon

namespace SectorGap.Point

theorem cluster {T : Theory} (op : Operators T) (u : VacuumUnique T)
    (W : ∀ k : ℕ, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → ℂ)
    (hW : ∀ k V, Continues T V (W k V)) (V : Fin 2 → T.L)
    {x y d : ℝ} (xy : x < y) (hd : 0 < d) :
    let a := fun t : ℕ => (W 4 (twice T.star V)
      (euclid (mirror x y (((t : ℝ) + 1) * d)))).re
    (∀ t : ℕ, ‖a (t+1)‖ ≤ a 0) ∧
    Tendsto (fun t : ℕ => a (t+1)) atTop (𝓝 (‖W 2 V (euclid (axis x y))‖^2)) := by
  intro a
  have core := Recon.Core.of_fields op.fields op.relativity.spectrum
  obtain ⟨κ,hκ⟩ := Recon.heatExists
  obtain ⟨A,hA,_⟩ := Recon.allPointVectors T core κ hκ
  obtain ⟨F,c,f,s⟩ := Recon.boundary T core κ hκ A hA 2 V
  have e := continues_unique (hW 2 V) c
  have hz := Recon.euclid_mem' (axis_order xy)
  have hz' := Recon.euclid_memP (positive xy hd)
  let b := fun t : ℕ => ((t:ℝ)+1)*d
  have bpos (t) : 0 < b t := mul_pos (by positivity) hd
  let v := (A 2 V (euclid (height x y d)) : T.H)
  have val : W 2 V (euclid (axis x y)) = ⟪(T.Ω : T.H),v⟫_ℂ := by
    rw [e hz, ← s _ hz (d - x), ← shifted, f _ hz']
  have g (t) : a t = ‖(A 2 V (euclid (height x y (b t))) : T.H)‖^2 := by
    have ht := Recon.euclid_memP (positive xy (bpos t))
    have gram := Recon.pointPairing T core κ hκ A hA W hW 2 2 V V _ ht _ ht
    unfold a twice
    rw [reflected, ← gram]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have z : a 0 = ‖v‖^2 := by simpa [v,b] using g 0
  have heat (t) : a (t+1) = ‖Band.smear T.U (κ (b t)) v‖^2 := by
    have shift : euclid (height x y (b (t+1))) =
        upAll (b t) (euclid (height x y d)) := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [euclid,upAll,height,axis,timePoint,b] <;> ring
    unfold v
    rw [g, shift, Pairing.heatPoints core hκ hA _ hz' (bpos t)]
  simp_rw [heat,z,val]
  constructor
  · intro t
    obtain ⟨β,p,q⟩ := hκ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((Recon.damping T.H T.U op.relativity.spectrum β κ p q).1 _ (bpos t) v) 2
  · apply heat_limit op u hκ v bpos
    have h : Tendsto (fun t : ℕ => (t:ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    exact h.atTop_mul_const hd

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {D : Decomposition M.T} {Y : D.Λ → Family M.T.L}

theorem sector_limit (B : Built S G o M) (F : Sector M.T) (op : Operators F.theory)
    (u : VacuumUnique F.theory) (Z : Family M.T.L) (hZ : ∀ k V, Continues F.theory V (Z k V))
    (V : Fin 6 → Label) (i : Index) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∀ t, ‖normTest M Z o V i r s (t+1)‖ ≤ normTest M Z o V i r s 0) ∧
    Tendsto (fun t => normTest M Z o V i r s (t+1)) atTop (𝓝 (‖read M Z V i r s‖ ^ 2)) := by
  have hd : 0 < mesh r s i.1 := by simpa using time_pos hr hs i.1 0
  obtain ⟨h,l⟩ := cluster op u Z hZ (M.read ∘ pair V i) (later_time hr hs i.1) hd
  unfold normTest read
  rw [norm_mul, mul_pow, adjoints B]
  refine ⟨fun t => ?_,l.const_mul _⟩
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h t) (sq_nonneg _)

end SectorGap.Point

#print axioms SectorGap.Point.cluster
#print axioms SectorGap.Point.sector_limit
