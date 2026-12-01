# Cliff40 01 — the literal composed kernel and an admitted bare calendar

**Issue:** [135](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/135). **Parent:** 116; **umbrella:** 134. **Route/gate:** Wilson–Majorana / C15. **Main input:** `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`. **Human operator:** Li Botao. **Author:** ChatGPT, GPT-6 Astra Pro, `/root/odd_calendar`. Separate reviews are explicitly AI reviews; no external human or Lean verification is asserted.

## New bounded result

The October route chose a composition of ratio-three Majorana kernels. Its actual matrix contact differs from the direct ratio-L contact. This packet retains the literal composed kernel, integrates all intermediate variables before eliminating the original fine field, and proves:

1. The exact full matrix contact, normalization and source pushforward for every finite allowed odd factor chain. The actual route uses `L=3^j`. Every original source is recovered when the retained source is zero; original physical zero modes are allowed.
2. For the literal ratio-three-chain kernel, the bare all-compact fluctuation gap

   \[
   |m|\le\gamma=\frac1{8jL^4(L-1)},\qquad
   \operatorname{Re}\left[D_W(m)+L^{-1}Q_L^Tc_L^{-1}Q_L\right]\ge\gamma I.
   \]

3. The original-fine-oriented-link analytic tube `epsilon=gamma/608` needed by the grouped inverse, with full matrix-contact dependence retained. Every intermediate coarse transport is expanded to original fine edges before this estimate.
4. Explicit post-ratio coupling entrances for the native support reserve and the complete far Gaussian-source coefficient price. A delayed changing calendar satisfies the source's numerical `Calendar.Fits` clauses, including its prospective-stage indexing, pre-ratio parameter order, `stepSlow`, `deep`, `Gentle`, and one period list for all levels.
5. An explicit growing, Gentle calendar for which the native grouping integer is zero: `Gentle` alone does not pay the fermion support cost.

The new gap comes from a conservative hierarchical-path estimate. A fine edge can recur in each substep; the factor j pays that recurrence. It is not the direct shortest-path bound relabelled as a composed-block result.

## Files

| File | Content |
|---|---|
| [composed_kernel_and_gap.md](composed_kernel_and_gap.md) | Exact kernel, all sources, geometry/seams, bare gap, fine-link tube, contact support. |
| [calendar_admission.md](calendar_admission.md) | Exact entrance inequalities, complete source price, numerical calendar construction, obstructed schedule. |
| [verify_calendar_kernel.py](verify_calendar_kernel.py) | Exact finite controls. |
| [certificate.json](certificate.json) | Full executed finite output, including all exact large entrance values. |
| [source_registry.json](source_registry.json) | Immutable proof inputs and matched October source hashes. |
| [CONTINUE.md](CONTINUE.md) | Next missing estimate and task/milestone distinction. |

## Executed checks and their scope

Run from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/01/verify_calendar_kernel.py --check
```

The author run exited zero. The certificate uses exact integers, rational arithmetic and SymPy 1.14.0; it uses no fitted floating bounds.

- All **400,689** hierarchical four-dimensional two-stage paths are enumerated, covering **6,561** fine endpoints. The exact maximum weighted edge congestion is **8,778**; the analytic conservative bound at this ratio is **209,952**. There are **49,928** words with a repeated fine edge. This is the literal centered geometry.
- The seam check covers every seam position in the declared periods at ratios 3, 9 and 27; the coarse thermal holonomy is exactly minus one.
- Three rational Gaussian fixtures retain all **12** spin/color coordinates and full-rank original source rows. Sequential and collapsed Schur, mixed-source, source-contact and oriented scalar data agree exactly, including a physical-Pfaffian-zero case. These fixtures are arbitrary noncommuting rational contractions satisfying the declared bounds; they are not mislabelled as actual geometric lattice averages. The analytic source-transform proof establishes the coefficient identity for arbitrary full inputs.
- Four explicit calendar entries at ratios **3, 9, 27, 81** satisfy the rational sufficient inequalities. The very large values in the certificate are sufficient bounds, not optimal entries or numerical approximations.
- Negative controls detect repeated hierarchical edges, substitution of the direct kernel, omission of the matrix-contact scalar, an underpaid cumulative ordered-direction factor, and the fast Gentle schedule obstruction.

The October declarations read for the calendar have SHA256 values matching their pinned `SOURCES.sha256`. This is source-integrity evidence only. No declaration has been newly compiled in Lean for this packet.

## Acceptance boundary

This is a **bounded solution of task 01's exact-kernel/bare-calendar obligation**, subject to its separate scope review. It preserves the chosen regulator and physical normalization. Numerical `Fits` compatibility assumes valid pre-ratio stage data and the separately supplied finite pure-gauge entry thresholds; it does not establish the gauge `BlockControl` or its thermal extension.

The actual generated interacting output still needs its own fluctuation gap, source-radius admission, complete conditional-measure estimates and next-input theorem. The normalized kernel can be collapsed without intermediate inverses; that does not supply separately positive interacting intermediate bodies. No complete C15, B08, C14 or C17 criterion is claimed. The official Wilson–Majorana score remains **40/100**.
