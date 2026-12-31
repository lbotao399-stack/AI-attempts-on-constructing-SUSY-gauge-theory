import LatticeDag.Mirror
import LatticeDag.FieldNodes

/-! No static labels in a mixture. We use the rank comparison in
LatticeDag.FieldNodes.fieldsInSectors_of_leaves with the larger kernel of
tests of integral zero, before passing to multiples of the identity. -/

noncomputable section

open Filter Topology Set Function
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open MeasureTheory Module Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes
namespace MassScalar

variable {P : Programme} {E : Euclid P}

theorem stationary_field {T : Theory} (f : Fields T) {V : T.L} (z : ∀ μ, T.der μ V = 0)
    (h : Test) (h0 : ∫ x, h x = 0) : T.field V h = 0 := by
  have dz (μ) (g : Test) : T.field V (dt μ g) = 0 := by
    have e := f.field_der V μ g _ (dt_apply μ g)
    rw [z, map_zero, LinearMap.zero_apply] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by split_ifs <;> simp)
  obtain ⟨k, one, -⟩ := StaticField.exists_far (0 : Test) (by simpa using (HasCompactSupport.zero : HasCompactSupport (0 : E4 → ℂ)))
  rw [StaticField.eq_integral (T.field V) dz k one h, h0, zero_smul]

theorem no_static (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (fe : FieldEquations P E) (sf : SectorFreeLimit P)
    (s : Selection P.R) (hs : EnergyZero (P.limit s).T)
    (D : Decomposition (P.limit s).T) (hD : Decomposes D)
    (v : (P.limit s).T.L) (dv : ∀ μ, (P.limit s).T.der μ v = 0) : v = 0 := by
  have B := built l c ch s
  letI := D.prob
  obtain ⟨a, lim, op⟩ := ((sf s hs D hD).and hD.operators).exists
  -- labels whose field in the sector sees only the integral of the test function
  let K : Submodule ℂ Label :=
    { carrier := {V | ∀ h : Test, ∫ x, h x = 0 → (D.F a).field ((P.limit s).read V) h = 0}
      zero_mem' := fun h _ => by simp
      add_mem' := fun {V W} hV hW h i => by rw [map_add, map_add, LinearMap.add_apply, hV h i, hW h i, add_zero]
      smul_mem' := fun c V hV h i => by rw [map_smul, map_smul, LinearMap.smul_apply, hV h i, smul_zero] }
  have le : null (E.G s) ≤ K := fun V hV h _ => by
    rw [← B.ker, LinearMap.mem_ker] at hV
    rw [hV, map_zero, LinearMap.zero_apply]
  have main (V) (hV : V ∈ K) : (P.limit s).read V = 0 := by
    obtain ⟨n, hn⟩ := label_exists_dim V
    obtain ⟨r, T, m, g, h, Γ, -, -, -, -, h0, t, ker⟩ := lim n
    have k1 : finrank ℂ ↥(K ⊓ Label.dim n) ≤ finrank ℂ ↥(freeNull ⊓ Label.dim n) := by
      refine rank_dim (J := Label.dim n) K _ T (fun q W => ∑ b,
        (innerₛₗ ℂ ((D.F a).field ((P.limit s).read (T q W)) (h q b) (D.F a).Ω : (D.F a).H)) ∘ₗ
          (D.F a).U.smooth.subtype ∘ₗ LinearMap.applyₗ (D.F a).Ω ∘ₗ LinearMap.applyₗ (h q b) ∘ₗ (D.F a).field ∘ₗ
            (P.limit s).read ∘ₗ (Label.dim n).subtype ∘ₗ T q) Γ ?_ (fun W V => ?_) fun V hV => ker V (hV V)
      · intro q W V hV
        rw [LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun b _ => ?_
        have := hV (h q b) (h0 q b)
        simp [this]
      · simp only [LinearMap.sum_apply]
        exact t V W
    have k2 := k1.trans (fe s n)
    haveI := labelDim_finite n
    have k3 := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right (Label.dim n) le) k2
    have : V ∈ null (E.G s) ⊓ Label.dim n := by rw [k3]; exact ⟨hV, hn⟩
    rw [← LinearMap.mem_ker, B.ker]
    exact this.1
  obtain ⟨V,rfl⟩ := B.onto v
  exact main V (fun h h0 => stationary_field op.fields dv h h0)

end MassScalar

#print axioms MassScalar.stationary_field
#print axioms MassScalar.no_static
