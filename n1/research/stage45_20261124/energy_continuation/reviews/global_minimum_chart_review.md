# Independent review of the global-minimum stationary chart

24 November 2026, Pacific date. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating agent.
Author of the reviewed theorem: curved-step agent.
Input: 8316bf4e302d1e3c734f433907e174c983628666.

**Accepted at the stated total-action and fixed-volume scopes.**
This identifies every global minimum with the actual analytic
stationary value on an explicit open domain. It supplies no
volume-uniform replacement for that domain.

## Reviewed objects

| Object | Git blob |
| --- | --- |
| step/global_minimum_stationary_chart.md | 0eec8301c2f93bc75a53090084bc43d19baa5360 |
| step/verify_global_minimum_chart_words.py | 65d78216a2bc7160569e0497fef0a5e688ea4859 |
| step/global_minimum_chart_words_certificate.json | 6f82047d20f3db2bcbfedcc03019e9c39ab22126 |

The actual scalar comparison and the complete all-depth stationary
theorem were checked as separate inputs. In particular, the latter
provides an action coefficient budget and a positive real Hessian,
not merely a formal stationary series.

## Checks

1. The full noncommuting root-forest words use at most six plaquettes
   for an internal edge and eighteen for a boundary edge. Every
   filling has distinct oriented faces with distinct residues in
   the side-three cube. Thus the individual filling estimates also
   hold on the smallest compatible periodic quotients. The root,
   endpoint and winding transports remain in the identities.
2. With the Wilson normalization \(S_W=2\sum_p\|1-U_p\|_{\rm op}^2\),
   the boundary filling costs \(9S_W\). Combining the squared
   triangle inequality with the independently proved mismatch
   estimate gives
   \[
   2(9S_W)+2\left(48S_W+\sum V_g\right)
      =114S_W+2\sum V_g
      \le\frac{114}{c}\mathcal S_j.
   \]
   The kernel potential is nonnegative on the entire compact
   domain, including a zero arithmetic average. The staircase
   competitor then gives \(1026C_{\rm gauge}S_W(\bar U)/c\).
3. The principal SU(2) chord inequality is valid on the entire
   principal interval:
   \(2\sin(|u|/4)\ge |u|/\pi\) for \(0\le |u|\le2\pi\).
   The displayed \(4104=4\cdot1026\) threshold therefore puts
   every minimizing nonforest link strictly inside radius \(r_*/2\).
   The other threshold \(2\delta_*^2\) puts each coarse plaquette
   in the stationary theorem's actual domain.
4. Pointwise uniqueness is proved separately from uniqueness of a
   coefficient-valued fixed point. For all degrees \(n\ge3\),
   \(n(n-1)2^{-(n-3)}\le6\). The complete rooted action budget
   bounds the Hessian row sums, and symmetry bounds the columns.
   Thus its real operator perturbation is at most
   \(32\mathcal M_Sr_*/s_0^3\le h_0/4\).
   Strict convexity on the full scalar-coordinate cube identifies
   every minimizing representative with the analytic stationary
   point. No unproved coefficient norm is imposed on a minimizing
   configuration.
5. About any flat coarse field, a four-link plaquette has chord at
   most \(2\sqrt3\,\rho\). All \(6V_c\) plaquettes therefore give
   \(S_W(\bar U)\le144V_c\rho^2\).
   The smaller radius
   \(\min\{\rho_*/2,\sqrt{\varepsilon_{\rm total}/(576V_c)}\}\)
   leaves a full factor-two open chart. The real identity identifies
   the analytic germs on overlaps; the complex composition is the
   existing stationary one. Arbitrary flat holonomies are included.

## Executed replay

    python3 -I -B n1/research/stage45_20261124/energy_continuation/step/verify_global_minimum_chart_words.py

The reviewer executed the script independently. All 324 exact
free-group identities passed, including 216 internal and 108
boundary positions, all per-link distinct-face checks, and all
side-three residue checks. The maxima were six and eighteen;
the total filling sizes were 324 and 648. This replay verifies
the finite word statements. The minimum, convexity and analytic
conclusions are the separate arguments reviewed above.

## Physical and scoring scope

The minimum is over every original compact configuration. Root-forest
gauge fixing compares representatives and leaves the exact gauge-orbit
integrations in the functional. The full opposite scalar compensation,
normalized kernel, Majorana fields, source hierarchy and interactions
remain. The \(V_c\) dependence of the flat coordinate radius is explicit.

The theorem does not prove the actual interacting coefficient envelope,
the critical physical source normalization, the mass trajectory, or
the output-to-next-input induction. B08, C14 and C15 receive no
completion credit from this result.
