# Actual selected cutoff index versus physical integration depth; exact native Filled bridge and scalar normalization

Original Common schedule blob c07cdcd69795530093b3566ba10ce8640ca61923 §1(1),(4) chooses increasing schedule and one cofinal sequence of selected actual physical depths N_2(k), matched to original depths. A plateau may contain arbitrarily many intermediate levels; one cutoff per plateau, not N_2(k)=k. Native LatticeGap/Limit.lean Trajectory.a : ℕ→ℝ is an arbitrary cutoff sequence, physical selected cutoff k can index the k-th retained depth. Native LatticeDag.Bounds.lean Notes D.R : Renormalization (massless tr), z and reference spacing D.a₀. Thus actual native R, z, gaugeDensity/Berezin at cutoff k remain exactly original common microscopic law at physical fine depth n(k):=N_2(k). Native FilledLeafSources.LocalExpansion (blob e1e0b569…) currently uses one natural N both as physical cutoff argument of wordInt D.R D.z i N and as terminal depth parameter of Actions P ... N. This is harmless if actual trajectory indexed so N literally actual depth; it is not automatic for selected sequence. Do not compress multiple physical RG steps into a single fictitious step at sequence index k or assume per-selected-step linear T=one old block.

## 1. Exact physical source scale binding for concrete H=1

Take native selected sequence tr.a k = a_{n(k)} of original increasing actual integration. Original scale S.d_l=log(a₀^2/a_l^2), fixed chosen D.a₀=a₀^2 (reference of second schedule), S.T_l=C_j L_{l+1} with actual strict reserve, S.P_l actual scale polynomial from original (7); not S.d(k) at selected sequence number. Actual depth n(k)≥k cofinal (strictly increasing selected depths), so fixed observer B.t eventually ≤n(k). Native physical period side d=3^i, a₀^2=1/(32·3^r) exactly original. For concrete H=1, ℓ=d/2=2m D.a₀ with m=8·3^{i+r} integer; all sixteen cells physical margins can be placed on native grid H=1, actual all-AP seams at every level. For each physical l≤n(k), volume V_l=(d/a_l^2)^4 =16(ℓ/D.a₀)^4 exp(4 S.d_l)=cells B.v exp(4d_l) exactly. Sources, Funded, Walk, Account use chronological indices l≤n(k), not k. Bare cross arrays empty at l=n(k); exact initial raw mark coeff uses R.ren i k from actual inverse list stages r…n(k)−1 and a_{n(k)}=tr.a k, sym Raw correction previous note. Native physical word and original selected integration therefore exactly matched, no alternate law.

## 2. One common unmarked scalar u0 (not observation-dependent re-normalization)

Native VacuumLower(tr,u) is for the SINGLE u used in all FilledNumerator(D,u), independent selected families/cell sizes. Original Common §1(3) gives physical u_0 at reference; choose u(i,k)=u_0(i,n(k)), actual total extracted scalar on same trajectory. Terminal Fock representation at fixed observer t naturally gives exp(−u_t) wordInt = ∫F_t. To use common u_0, set F_0=e^{u_t−u_0}F_t, absorbing this same deterministic factor into compatible unmarked ket ONCE for each full term, not once per label/record and not a redefinition of physical denominator. Integration schedule (5) literal |u_l−u_{l+1}|≤C'_j(1+log x_{l+1}) n_l^4 (=C'_j... V_l). Since observer t fixed before cutoff and period, |u_t−u_0|≤Σ_{l<t} C_l V_l≤C_t V_t, C_t independent i,k, same actual unmarked fitted history. V_t=cells(ℓ/a_t)^4. Original absolute terminal unmarked ket allowance exp(cells B.u) can be increased by fixed C_t(ℓ/a_t)^4 in B.u, chosen before N and period for that cell size. Then exact OrderedActions norm includes common scalar conversion. If already using u_0 no further factor. No assertion of scalar convergence or new vacuum lower; Common lower remains same u_0. This repairs shorthand earlier observer scalar u_t when comparing across CellSources families.

## 3. Exact native bridge decoupling chronological depth and cutoff index (no new physical hypothesis)

The existing FilledIntegral.integrate_one bound is independent of actual depth parameter once B.t≤depth and k_labels≤B.k*cells. FilledNumerator only asks an eventual physical cutoff bound, not the internal depth index. Therefore direct bridge is cleaner than reindexing the physical trajectory or padding fake RG steps. Preserve exact current Actions P w.length cells depth (same Sources/Account/OrderedActions). Only adjust where their internal depth is used; actual microscopic word argument stays k. This is a source-interface clarification, not a new assumed bound. At cutoff k, take exactly depth=n(k) (all physical steps), with actual equal integral as before. Existing CellSources is recovered if depth=k, so no weakening of intended physical proof.

```lean
import XuGap.FilledLeaf

noncomputable section
open LatticeGap GoT Filter MeasureTheory LatticeDag.BoundsSplit
namespace XuGap.Filled

variable {tr : Trajectory} {S : Scale} {B : Data}
    (D : Notes tr) (u : ℕ → ℕ → ℝ) (P : Plan S B)

/-- Literal selected cutoff k and actual physical chronological depth n.
Use identical Actions and actual reference probability. -/
def LocalExpansionDepth432 (i H k n : ℕ) (w : Word) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (F : Ω → ℂ),
    IsProbabilityMeasure μ ∧ Integrable F μ ∧
    (Real.exp (-u i k) : ℂ) * wordInt D.R D.z i k w = (∫ y,F y ∂μ) ∧
    ∀ᵐ y ∂μ, F y ∈ closure {v | Actions P w.length ((2*H)^4) n v}

theorem localDepth_undivided432 {i H k n : ℕ}{w : Word}
    (ht : B.t ≤ n) (hwk : w.length ≤ B.k*((2*H)^4))
    (h : LocalExpansionDepth432 D u P i H k n w) :
    ‖wordInt D.R D.z i k w‖ ≤ Real.exp (u i k)*P.base^((2*H)^4) := by
  obtain ⟨Ω,m,μ,F,hμ,hF,he,hy⟩:=h
  haveI : IsProbabilityMeasure μ:=hμ
  have hr : ∀ᵐ y ∂μ, Reading P w.length ((2*H)^4) n 1 (F y) :=
    hy.mono fun _ hh=>actions_read hh
  have hh:=integrate_one ht hwk hr
  rw [←he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hh
  rwa [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hh

/-- Same intended CellSources query, now with actual cofinal physical
depth map from chosen trajectory explicitly supplied. -/
def CellSourcesDepth432 (depth : ℕ → ℕ) : Prop :=
  ∀ (𝓥 : Finset Label) (k m : ℕ) (δ : ℝ),
    (∀ V ∈ 𝓥,V ∈ D.G) → 0<m → 0<δ →
    ∃ (r:ℕ)(S:Scale)(B:Data)(P:Plan S B), k≤B.k ∧
    ∀ᶠ i in atTop, ∀ H:ℕ,tr.side i=2*H*(2*m*D.a₀) →
    ∀ᶠ N in atTop, B.t≤depth N ∧ ∀ w:Word,
      Filled 𝓥 k r δ (2*m*D.a₀) δ (grid H) w →
        LocalExpansionDepth432 D u P i H N (depth N) w

theorem cell_numeratorDepth432 {depth : ℕ → ℕ}
    (h : CellSourcesDepth432 D u depth) : FilledNumerator D u := by
  intro 𝓥 k m δ h𝓥 hm hδ
  obtain ⟨r,S,B,P,hk,hp⟩:=h 𝓥 k m δ h𝓥 hm hδ
  refine ⟨P.base,r,?_⟩
  filter_upwards [hp] with i hi H hH
  filter_upwards [hi H hH] with N hn w hw
  have hc := (filled_count hw).trans (Nat.mul_le_mul_right _ hk)
  exact localDepth_undivided432 D u P hn.1 hc (hn.2 w hw)

theorem cell_boundDepth432 {depth : ℕ → ℕ}
    (hv : VacuumLower (tr:=tr) u) (h : CellSourcesDepth432 D u depth) :
    FilledCells D := filledCells hv (cell_numeratorDepth432 D u h)

end XuGap.Filled
```

Unreplayed exact syntax guard: exponent native goal K ^ (2 * H) ^ 4 parsed right-associative as original FilledLeaf; simpa if parentheses needed. Actual D.R trajectory massless tr still physical size/spacings unchanged. In localDepth_undivided rewrites use exact at hh as written. No need word_integral since target directly wordInt. Same reference probability, no inserted density. This bridge can be formalized independent heavy physical estimates; full actual CellSourcesDepth remains physical source, not proved by receiver. For fixed concrete H=1 the physical n(k) terminal Actions hypothesis uses previously frozen actual Sources/Account/OrderedActions, not all families. No grade.

Alternative if original canonical trajectory is reparameterized by actual depths with repeated most recent selected physical regulator: above actual n(k) up to outer index N use empty Sheet (localSet,crossSet empty), since Sources.rule only cross output, actual cross at n(k) already empty. This technically pads finite positive receipts without inserting physical RG step; rank/action/account unchanged. But no need to modify trajectory when direct depth-index bridge above preserves existing physical regulator and limit exactly.

D01 NARROW ACCEPT §§1–3. All a₀^2, a_l^2 above denote scheme superscript (2), i.e. a₀^{(2)}, a_l^{(2)} of original Common schedule, NOT squared spacings. Original common u0 and actual chronological depth bridge exact. Optional padding not needed. Source-only.
