import SectorGap.ReverseFlux

/-!
# The stress Ward identity from a reversed mixed relation

Use the same multiplier for the improvement and the translation
of the surrounded field. It may vanish. No division occurs in the
direction proving the Ward identity.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes
open LatticeDag.Xi LatticeDag.WardLabels LatticeDag.Charges
namespace SectorGap.ReverseWard

variable {T : Theory} {ω : Word T.L → ℂ} {g F : Test} {l : Word T.L}

def bracket (T : Theory) (α β : Fin 2) : Module.End ℂ T.L :=
  T.δb β * T.δ α + T.δ α * T.δb β

def At (T : Theory) (V : T.L) (b : ℝ) : Prop :=
  (∀ β μ α, component T β μ α = (b : ℂ) • T.δb β (T.J μ α)) ∧
  (∀ α β, T.dd α β V = (b : ℂ) • bracket T α β V)

theorem flux (L : Local T ω)
    (w : ∀ α, Ward T ω (fun μ => T.J μ α) (T.δ α) ∧
      Ward T ω (fun μ => T.Jb μ α) (T.δb α))
    (cs : CurrentSpinT T) (sp : ChargeSpinT T) (p : Ordered.Plateau g F (tests l))
    {V : T.L} {b : ℝ} (h : At T V b) (ν : Fin 4) :
    shell (T := T) ω (fun μ => T.Θ μ ν) g F l V = ω ((T.der ν V,g) :: l) := by
  refine comp_eq (X := fun j => shell (T := T) ω (fun μ => T.Θ μ j) g F l V)
    (Y := fun j => ω ((T.der j V,g) :: l)) (fun α β => ?_) ν
  rw [← flux_projection L p, ← translation_projection L p.sep]
  have e : (fun μ => component T β μ α) = fun μ => (b : ℂ) • T.δb β (T.J μ α) :=
    funext fun μ => h.1 β μ α
  rw [e,shell_smul L p V _ (fun μ => T.δb β (T.J μ α)),all_nested L w cs sp p,
    h.2,w_smul L _ p.sep]
  rfl

theorem stress (L : Local T ω)
    (w : ∀ α, Ward T ω (fun μ => T.J μ α) (T.δ α) ∧
      Ward T ω (fun μ => T.Jb μ α) (T.δb α))
    (cs : CurrentSpinT T) (sp : ChargeSpinT T)
    (h : ∀ V, ∃ b, At T V b) (ν : Fin 4) :
    Ward T ω (fun μ => T.Θ μ ν) (T.der ν) := by
  intro V g F l a c d f
  obtain ⟨b,hb⟩ := h V
  exact flux L w cs sp (g := g) (F := F) (l := l) ⟨a,c,d,f⟩ hb ν

theorem necessary (ha : T.a ≠ 0) (cv : CurrentVariationsT T) (mx : ChargeSquare.MixedAt T)
    (V : T.L) : At T V T.a⁻¹ := by
  have a := Complex.ofReal_ne_zero.mpr ha
  constructor
  · intro β μ α
    rw [cv.δbJ,Complex.ofReal_inv,inv_smul_smul₀ a]
    rfl
  · intro α β
    change _ = _ • (T.δb β (T.δ α V) + T.δ α (T.δb β V))
    rw [add_comm,mx α β,Complex.ofReal_inv,inv_smul_smul₀ a]

end SectorGap.ReverseWard

#print axioms SectorGap.ReverseWard.flux
#print axioms SectorGap.ReverseWard.stress
#print axioms SectorGap.ReverseWard.necessary
