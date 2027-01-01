import SectorGap.ReverseNested

/-!
# Read out the four stress fluxes

The curl and the divergence improvement disappear separately.
We use the two identities of WardLabels.flux_stress in the
opposite direction, before any stress Ward law has been assumed.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes
open LatticeDag.Xi LatticeDag.WardLabels LatticeDag.Charges
namespace SectorGap.ReverseWard

variable {T : Theory} {ω : Word T.L → ℂ} {g F : Test} {l : Word T.L}

def component (T : Theory) (β : Fin 2) (μ : Fin 4) (α : Fin 2) : T.L :=
  ∑ ν, tm ν α β •
    (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)

theorem flux_projection (L : Local T ω) (p : Ordered.Plateau g F (tests l))
    (V : T.L) (α β : Fin 2) :
    shell (T := T) ω (fun μ => component T β μ α) g F l V =
      ∑ ν, tm ν α β • shell (T := T) ω (fun μ => T.Θ μ ν) g F l V := by
  have q (μ) : SepA (partialT μ F :: tests ((V,g) :: l)) :=
    RingSplit.sep_flux p.sep p.cpt p.one p.away μ
  have e (μ) : ω ((component T β μ α, partialT μ F) :: (V,g) :: l) =
      ∑ ν, tm ν α β * (ω ((T.Θ μ ν, partialT μ F) :: (V,g) :: l) +
        1 / 2 * ω ((T.C1 μ ν, partialT μ F) :: (V,g) :: l) +
        1 / 4 * ω ((T.C3 μ ν, partialT μ F) :: (V,g) :: l)) := by
    rw [component,w_sum L _ _ (q μ)]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [w_smul L _ (q μ),w_add L (q μ),w_add L (q μ),w_smul L _ (q μ),w_smul L _ (q μ)]
  simp only [shell,e,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, flux_C1 L ν q, flux_C3 L ν q,mul_zero,mul_zero,add_zero,add_zero]

theorem translation_projection (L : Local T ω) (p : SepA (g :: tests l))
    (V : T.L) (α β : Fin 2) :
    ω ((T.dd α β V,g) :: l) = ∑ ν, tm ν α β • ω ((T.der ν V,g) :: l) := by
  rw [Theory.dd,LinearMap.sum_apply,w_sum L _ _ p]
  exact Finset.sum_congr rfl fun ν _ => by rw [LinearMap.smul_apply,w_smul L _ p,smul_eq_mul]

theorem shell_smul (L : Local T ω) (p : Ordered.Plateau g F (tests l)) (V : T.L)
    (c : ℂ) (J : Fin 4 → T.L) :
    shell (T := T) ω (fun μ => c • J μ) g F l V =
      c * shell (T := T) ω J g F l V := by
  unfold shell
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => w_smul L _ (RingSplit.sep_flux p.sep p.cpt p.one p.away μ)

end SectorGap.ReverseWard

#print axioms SectorGap.ReverseWard.flux_projection
#print axioms SectorGap.ReverseWard.translation_projection
#print axioms SectorGap.ReverseWard.shell_smul
