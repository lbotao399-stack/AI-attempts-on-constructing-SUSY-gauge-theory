import SectorGap.MixedSquare

/-!
# A nested supercurrent flux for an arbitrary field

WardLabels.nested uses a parity eigenfield. Extend it by
linearity at the surrounded position. An arbitrary spectator
word stays fixed, including its order and all its test functions.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes
open LatticeDag.Xi LatticeDag.WardLabels LatticeDag.Charges
namespace SectorGap.ReverseWard

variable {T : Theory} {ω : Word T.L → ℂ} {g F : Test} {l : Word T.L}

def shell (ω : Word T.L → ℂ) (J : Fin 4 → T.L) (g F : Test)
    (l : Word T.L) (V : T.L) : ℂ :=
  ∑ μ, ω ((J μ, partialT μ F) :: (V,g) :: l)

theorem shell_linear (L : Local T ω) (J : Fin 4 → T.L) (p : Ordered.Plateau g F (tests l))
    (c : ℂ) (V W : T.L) :
    shell (T := T) ω J g F l (c • V + W) =
      c * shell (T := T) ω J g F l V + shell (T := T) ω J g F l W := by
  unfold shell
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ =>
    L.rules.label [(J μ,partialT μ F)] l V W c g
      (RingSplit.sep_flux p.sep p.cpt p.one p.away μ)

theorem all_parities (L : Local T ω) (J : Fin 4 → T.L) (d : Module.End ℂ T.L)
    (p : Ordered.Plateau g F (tests l))
    (h : ∀ V e, T.par V = (e : ℂ) • V → (e = 1 ∨ e = -1) →
      shell (T := T) ω J g F l V = ω ((d V,g) :: l)) (V : T.L) :
    shell (T := T) ω J g F l V = ω ((d V,g) :: l) := by
  have k (e : ℂ) (he : e = 1 ∨ e = -1) :
      e * shell (T := T) ω J g F l (T.par V) + shell (T := T) ω J g F l V =
        e * ω ((d (T.par V),g) :: l) + ω ((d V,g) :: l) := by
    rw [← shell_linear L J p]
    have a : T.par (e • T.par V + V) = e • (e • T.par V + V) := by
      rw [map_add,map_smul,Xi.par_par,smul_add,smul_smul,
        show e * e = 1 by rcases he with rfl | rfl <;> simp,one_smul,add_comm]
    rw [h _ _ a he,map_add,map_smul]
    exact L.rules.label [] l (d (T.par V)) (d V) e g p.sep
  linear_combination (k 1 (.inl rfl) + k (-1) (.inr rfl)) / 2

theorem all_nested (L : Local T ω)
    (w : ∀ α, Ward T ω (fun μ => T.J μ α) (T.δ α) ∧
      Ward T ω (fun μ => T.Jb μ α) (T.δb α))
    (cs : CurrentSpinT T) (sp : ChargeSpinT T)
    (p : Ordered.Plateau g F (tests l)) (α β : Fin 2) (V : T.L) :
    shell (T := T) ω (fun μ => T.δb β (T.J μ α)) g F l V =
      ω ((T.δb β (T.δ α V) + T.δ α (T.δb β V),g) :: l) :=
  all_parities L _ (T.δb β * T.δ α + T.δ α * T.δb β) p
    (fun _ _ hV he => nested L (w α).1 (w β).2 (fun μ => cs.par.1 μ α)
      (fun μ => cs.par.2 μ β) (Charges.par_δ sp α) (Charges.par_δb sp β)
      hV he p.sep ⟨p.cpt,p.one⟩ p.away) V

end SectorGap.ReverseWard

#print axioms SectorGap.ReverseWard.shell_linear
#print axioms SectorGap.ReverseWard.all_parities
#print axioms SectorGap.ReverseWard.all_nested
