import ExponentIdentities

/-! Coefficientwise limits of the exact finite graded source operation.
This is only the finite-polynomial receiver, not the analytic source
convergence. The same finite list is fixed throughout and its mask count is
finite; no rates or uniformity in word length are invented. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Exponent
open Step17Prep.Subset Filter
open scoped Topology BigOperators
variable {L I : Type} {l : Filter I}

/-- Simultaneous coefficient limits pass through actual signed positional
convolution, including repeated label values. -/
theorem conv_tendsto (grade : L → Bool) (F G : Coeff L)
    (Fn Gn : I → Coeff L) (hF : ∀ w,Tendsto (fun i => Fn i w) l (𝓝 (F w)))
    (hG : ∀ w,Tendsto (fun i => Gn i w) l (𝓝 (G w))) (w : List L) :
    Tendsto (fun i => conv grade (Fn i) (Gn i) w) l (𝓝 (conv grade F G w)) := by
  unfold conv correctedValue
  generalize splits grade w = ps
  induction ps with
  | nil => exact tendsto_const_nhds
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (((hF p.removed).const_mul p.sign).mul (hG p.kept)).add ih

theorem power_tendsto (grade : L → Bool) (D : Coeff L) (Dn : I → Coeff L)
    (hD : ∀ w,Tendsto (fun i => Dn i w) l (𝓝 (D w))) (n : ℕ) :
    ∀ w,Tendsto (fun i => power grade (Dn i) n w) l (𝓝 (power grade D n w)) := by
  induction n with
  | zero => intro w; exact tendsto_const_nhds
  | succ n ih =>
    intro w
    exact conv_tendsto grade D (power grade D n) Dn (fun i => power grade (Dn i) n) hD ih w

/-- The finite literal exponential is continuous coefficient by coefficient:
there is no infinite-series interchange hidden in this limit. -/
theorem actualExp_tendsto (grade : L → Bool) (D : Coeff L) (Dn : I → Coeff L)
    (hD : ∀ w,Tendsto (fun i => Dn i w) l (𝓝 (D w))) (w : List L) :
    Tendsto (fun i => actualExp grade (Dn i) w) l (𝓝 (actualExp grade D w)) := by
  unfold actualExp
  simp_rw [truncExp_apply]
  apply tendsto_finsetSum
  intro n hn
  exact (power_tendsto grade D Dn hD n w).const_mul _

/-- Physical scalar convolution identity survives any nontrivial coefficient
limit with the same source/correction/exponent indexing. -/
theorem source_identity_limit [l.NeBot] (grade : L → Bool) (D Z Zbar : Coeff L)
    (Dn Zn Zbarn : I → Coeff L)
    (hD : ∀ w,Tendsto (fun i => Dn i w) l (𝓝 (D w)))
    (hZ : ∀ w,Tendsto (fun i => Zn i w) l (𝓝 (Z w)))
    (hbar : ∀ w,Tendsto (fun i => Zbarn i w) l (𝓝 (Zbar w)))
    (hid : ∀ i, Zbarn i = conv grade (actualExp grade (Dn i)) (Zn i)) :
    Zbar = conv grade (actualExp grade D) Z := by
  funext w
  have h := conv_tendsto grade (actualExp grade D) Z (fun i => actualExp grade (Dn i)) Zn
    (actualExp_tendsto grade D Dn hD) hZ w
  have he : (fun i => Zbarn i w) = (fun i => conv grade (actualExp grade (Dn i)) (Zn i) w) := by
    funext i; rw [hid i]
  have hb := hbar w
  rw [he] at hb
  exact tendsto_nhds_unique hb h

#print axioms conv_tendsto
#print axioms power_tendsto
#print axioms actualExp_tendsto
#print axioms source_identity_limit
end Step17Prep.Exponent
