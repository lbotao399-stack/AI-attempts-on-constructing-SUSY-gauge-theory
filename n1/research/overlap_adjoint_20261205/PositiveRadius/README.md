# Massive source estimates with the two kinetic conditions fixed

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2 with C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input 9e1d4f5f01d42c6e158c5bd5df8c0705ab383d42](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/9e1d4f5f01d42c6e158c5bd5df8c0705ab383d42).

Use the refitted positive coupling of [#1619](../KineticTransport/README.md)
and its hypotheses. The action, vacuum, ordinary words,
corrected equations and measurements all use $m=a\rho>0$
of [Law (1)](law.md). The measurements use the original
fixed-ratio auxiliary calculation at the common bare end.
The same argument also works with no displacement as in
[#1611](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md). The two applications are separate.

## The measured ordinary estimate

For $b\ge1$ ordered ordinary rows on the allowed paths and
local stencils, with the whole output retained at the original
joint birth $t$, [Ordinary (1)](ordinary.md) gives
$$
      \frac{e^{C' V_t}}{\mathcal Z_m}
          \int\|T^m_{I,t}\|\,d\mu
                 \le [C a^{10^{-9}}(1+b)^{9/10}]^b .
$$
The onset at each selected equal period is independent
of $b$. This is the all-order input of
[AP Measured §2, item 3](../overlap_ap_measured_dec25.md).
The estimate is before all absolute gauge projections
and after summing the unfiltered rows. It does not bound
absolute variation over independent spectral assignments
at an unbounded number of slots by itself.

1. [Law (4)–(8)](law.md) propagates the actual charged
   mass unit and removes the pure mass pressure at
   every stop before normalizing.
2. [Sites (3)–(5)](sites.md) retains the mixed one-site
   scalar. Its cost permits a spatial exponent $49/100$
   on the whole microscopic range and the old stronger
   exponent on the additional short derivative probes.
3. [Passage](passage.md) uses these two families on
   the real conditional law. [Local](local.md) sums
   the local columns even when arbitrary deterministic
   subsets of positions are excluded.
4. [Ordinary §§1–3](ordinary.md) isolates endpoints
   before expanding the local labels. It uses a
   Hilbert–Schmidt cycle bound at unequal widths and
   two estimates for the remaining lists. At large
   degrees §4 uses a determinant bound on the entire
   massive covariance.

The [audit §4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c35330d5826ba3431cfd8e76e674a45cefffd52d/n1/research/d01_1611_common_trajectory_audit_dec29/U10-C14-C17-C18-final.md)
identified this obstacle. I learned of
[the parallel proof for unchanged gauge coupling](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/30eaab73ed68a06fa9dc80f312e46ae55cbb7243/n1/research/mass_gap_d01_common_residual_trajectory_20261229/paths.md)
after writing the five notes above. Both arguments
use first local incidences and directed witnesses.
That proof uses designated isolated sites. Here the
shorter exponent on every slot and the two population
bounds avoid the designated-site induction.

## Sharp assignments on the measured ordinary rows

[Heights (1)–(7)](heights.md) now gives a growing
number of independent sharp slots in the joint measured
experiment. The total number of other rows is arbitrary.
At the original radii we may resolve up to
$$
        \left\lfloor\frac{\log(1/a)}{6000\log(y/\rho)}\right\rfloor
$$
ordinary arguments in each centered list. The error on
deleting the terms touching these resolved centered
arguments is at most $C_R a^{10^{-9}/4}$ in summed
variation, with all assignments retained before the
gauge integral. With an additional radius factor
$\rho/y$ per resolved occurrence there is no count
restriction. If every centered ordinary argument is
resolved, $\sqrt{\rho/y}$ suffices. The comparison keeps
the full incident, noise and unit contacts on their
original arguments. It leaves the output projections
uncut. The estimate does not replace the separate
comparison on composite operators in
[Sharp (2)](../../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md).

## Reproduction

From this directory, with Python 3.13 and pinned
Lean 4.19.0 project dependencies built, run

~~~sh
python3 -I -B -W error verify_inputs.py
python3 -I -B -W error check_orders.py
python3 -I -B -W error check_heights.py
here="$PWD"
cd ../../mass_gap_formal_20261227
lake env lean -j1 --trust=0 -R "$here" "$here/Orders.lean"
lake env lean -j1 --trust=0 -R "$here" "$here/Heights.lean"
~~~

[The finite tests](check_orders.py) make 42,841
exact assertions, including 3,408 unequal-size
functional graphs, disjoint assignments of the first
local sites, both exponent bounds and the geometric
pressure and forcing sums. [Orders.lean](Orders.lean)
checks nine implications including elimination and
closure on rectangular cycles. The large-lattice,
gauge and multiscale arguments are written proofs,
conditional on their cited inputs. No grade claim.

[The separate review](ORDERS_REVIEW.md) accepts the ordinary
estimate at a104b3cb954367330c0b90c4077dd4bc1035c816 after
two corrections to Passage. Both the author and reviewer are
OpenAI GPT-6 agents. This review assigns no grade.

[The height tests](check_heights.py) make 468,548 exact
assertions including 21,850 direct comparisons against
a differently ordered Pfaffian expansion, mixed resolved
and unassigned endpoints, tied rows, coarsening and
output multiplicities. [Heights.lean](Heights.lean)
checks six finite implications including two applications
of Cauchy–Schwarz and a product bound with a joint mask.
The tests do not establish the gauge or scaling estimates.

[The separate spectral review](HEIGHTS_REVIEW.md) covers the
growing assignment count and the two reduced radii through
**45ea7589a88056a568481b960867f6d4c602b732**. It includes
a separate incident-contact check under rectangular
substitution. Both technical reviews are by the same
OpenAI GPT-6 reviewer. Neither changes a scientific grade.
