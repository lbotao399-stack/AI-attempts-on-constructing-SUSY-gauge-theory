import ConnectedGas.Input

/-! Identify the full sum on a finite input polynomial with the literal exterior exponential read order by order. The sum includes scalar terms and the vacuum order. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths PhysicalKeys GroupedPaths ActualExteriorCoefficientRead851
variable {Ω Y I : Type} {N n : ℕ} {α s q h : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    {d : I → ℕ} (key : ∀ i, Fin (d i) ↪ Fin N)
open ActualWickTablePolynomial851
variable [Fintype Y] [LinearOrder Y] {R B η : ℝ}
    (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (op : A.cap (s/R^3)) (p : C.cap (B*R^2)) (sq : squareRows C.price q)
variable (c : Ω → I → ℂ) (x : Ω) (y : Finset Y)
variable {S : Type} [DecidableEq S] (slot : S → Fin N) (seqs : I → List S)
    (same : ∀ i, (seqs i).map slot = (List.finRange (d i)).map (key i))
    (skew : ∀ i j, C.read x (slot i) (slot j) + C.read x (slot j) (slot i) = 0)
    (pay : ∀ v : Finset I, ∑ i ∈ v, ‖weighted (d := d) h c x i‖ *
      (widthCost s q 1 B/R^3)^(d i) ≤ η)

variable [Fintype I]

include ha pr cap hs hb cut op p sq same pay in
theorem every_order :
    let f := fun t : series (PhysicalKeys.roster A C k key (s/R^3) q h) =>
      ordered A C k key (weighted (d := d) h c) t.2 x y
    let read := observe slot (C.read x) skew (A.read x) [] [] y
    Summable f ∧ (∑' t, ‖f t‖) ≤ Real.exp η ∧
      ∀ n : ℕ, HasSum (fun u => f ⟨n,u⟩) ((h:ℂ)^y.card * read (seriesTerm seqs (c x) n)) := by
  intro f read
  have v := unrestricted A C k key ha pr cap hs hb cut op p sq (weighted (d := d) h c) x y pay
  refine ⟨v.1,v.2,fun n => ?_⟩
  have fiber := v.1.sigma_factor n
  have eq := sum_fibers A C k key ha ((pow_pos pr 3).trans_le cap)
    (div_nonneg hs (pow_nonneg pr.le _)) op p sq c x y
    (input_zero A C key slot seqs same x y skew) fiber
  rw [extract,Finset.mul_sum]
  unfold read
  simp_rw [← input_read A C key slot seqs same x y skew]
  have total := eq.tsum_eq
  rw [tsum_fintype] at total
  rw [total]
  exact fiber.hasSum

include ha pr cap hs hb cut op p sq same pay in
theorem exponential_read :
    let f := fun t : series (PhysicalKeys.roster A C k key (s/R^3) q h) =>
      ordered A C k key (weighted (d := d) h c) t.2 x y
    let read := observe slot (C.read x) skew (A.read x) [] [] y
    HasSum (fun n : ℕ => (h:ℂ)^y.card * read (seriesTerm seqs (c x) n)) (∑' t, f t) := by
  have v := every_order A C k key ha pr cap hs hb cut op p sq c x y slot seqs same skew pay
  exact v.1.hasSum.sigma v.2.2

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.every_order
#print axioms XuGap.ConnectedGas.exponential_read
