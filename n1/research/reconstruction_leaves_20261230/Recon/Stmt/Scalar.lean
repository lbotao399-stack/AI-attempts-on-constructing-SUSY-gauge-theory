import LatticeDag.Split.Lattice

/-!
# A comparison of scalars in place of `OnePoint`

`OnePoint` is a lower bound of `e^{-u₀} Z_A` in all volumes. The notes prove it by induction in the period. The induction, the inequality of three lines and the first boxes
are analysis; what the notes add from the construction is `ScalarShift`: one lattice, read as the box `(i + lK, N)` or as the box `(i, N + K)` at the same bare coupling,
has two scalars `u₀`, and these differ by at most a constant times the volume.
-/

noncomputable section
open Set LatticeGap

namespace Recon

/-- **Leaf. Core.** At the same bare coupling the scalar of the box `(i + lK, N)` exceeds that of the box `(i, N + K)` by at most `η` times the volume, with one `η` for all
periods and cutoffs. `β_δ(i + lK, N) = β_δ'(i, N + K)` says that both are the same lattice with the same action.

[OA `overlap_division_periods_dec24.md` §2: "The partition functions coincide without compensation. ... Thus at real parameters `|u_0-u'_1| ≤ [w(x)+w(x+ℓ)] V_0/1000`. The extra
step costs `|u'_1-u'_0| ≤ C_{L,h}(1+log(x+ℓ))V_0/L^4`"; OA `overlap_occupied_reset_dec24.md` (1): "`|u_s-u_{s+1}| ≤ C_{L,h}(1+log y)n_s^4`"; the range of `δ` is that of OA
`overlap_vacuum_energy_zero_dec26.md` (15).]

The note states one step, `(i - k, N + 1)`. For `K` steps the first comparison is made at the level `K` of the second box, and the `K` extra steps of Reset (1) are added:
`Σ_{s<K} C (1 + log x_{s+1}) L^{-4(K-s)} V₀`. For `K` steps the number `x` of the notes must be large after `K` is chosen; this is allowed, because `K` depends on `L` only (Vacuum energy, §3 and (15)).
`V₀` is the number of sites at level 0, a fixed multiple of `side⁴`. The notes bound the absolute value; only this side is used.

The premise is equality of the bare couplings at a given `δ`, while Periods §2 starts from the solution in the box and finds some `δ`. The two are equal, because the bare coupling is strictly
increasing on the real interval of the disk (OA `overlap_occupied_trajectory_dec24.md` (6), l. 226-231).

`N = 0` here is `N = 1` of the notes, through `j = j₀ + l` in `Lattices`. The two older notes are written for spin antiperiodic in time only; OA `overlap_antiperiodic_hierarchy_dec25.md`
§2 (l. 140-143) carries them over to the ensemble A, antiperiodic on all four axes. The proof of this leaf must not use `OnePoint` or the target note (Periods (3)). -/
def ScalarShift {fam : CouplingFamily} (S : LatticeDag.Energy.Disk fam) (l K : ℕ) (C₁ : ℝ) : Prop :=
  ∃ η : ℝ, ∀ i N, ∀ δ ∈ Icc (fam.lo + C₁) fam.hi, ∀ δ' ∈ Icc (δ - C₁) δ, (fam.tr δ).β (i + l * K) N = (fam.tr δ').β i (N + K) →
    S.w δ (i + l * K) N ≤ S.w δ' i (N + K) + η * S.L (i + l * K) ^ 4

end Recon
