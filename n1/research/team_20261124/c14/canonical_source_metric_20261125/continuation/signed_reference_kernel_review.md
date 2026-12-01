# Independent AI review: signed reference and terminal kernel

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating
agent. Author reviewed: the separately tasked quartic_full_space_review
agent. Date: 2026-11-24 (America/Los_Angeles). Issue #14.
This is an independent AI mathematical review within this task, not
external human refereeing or formal verification.

Reviewed proof: signed_reference_kernel_normalization.md, Git blob
51d819307e97743252ba08b46ed212fafa3d45fe. The precise pinned inputs and
their blob hashes are in signed_reference_sources.json.

## Mathematical acceptance

The proof is accepted at its explicitly stated reference scope.

1. The actual flat comparison is kept as an integral before its lower bound
   is used. If this integral is \(a\), the source lower bound is \(q>0\)
   and the absolute error is \(\delta<q\), then
   \[
   \frac{a+\delta}{a-\delta}-\frac{q+\delta}{q-\delta}
   =\frac{2\delta(q-a)}{(a-\delta)(q-\delta)}\le0.
   \]
   The exact inherited coupling definition gives
   \(\delta/q=\tfrac12\sqrt{g/g_*}\). Hence the bound by three and the
   negative-part estimate follow on precisely the stated domain.

2. The Haar denominator is retained. With \(s=4/g_{\rm last}^2\) and
   \(0\le r\le1\), direct bounds on
   \(e^{(1-r)s\operatorname{Tr}W/2}\) imply
   \(e^{-(1-r)s}Z(rs)\le Z(s)\le e^{(1-r)s}Z(rs)\).
   This proves the exact kernel extrema \(e^{-s}/Z(s)\) and
   \(e^s/Z(s)\), including \(r=0\). Their full outgoing-link ratio is
   \(\exp(32V_{\rm out}/g_{\rm last}^2)\).

3. The signed-mixture calculation is correct. If the kernel bounds are
   \(k_-\le K\le k_+\), its normalized signed marginal lies between
   \(k_--(k_+-k_-)Z_-/Z\) and
   \(k_++(k_+-k_-)Z_-/Z\). On the paper's coupling interval,
   \(Z_-/Z\le[2k_+/k_--1]^{-1}\). The correction is at most
   \(k_-/2\), proving the lower half-kernel bound and an upper bound
   \(k_++k_-/2\le3k_+/2\).

4. The source argument uses all complementary Pfaffians at radius
   \(M^{-1/2}\); it never divides a source coefficient by a vacuum
   Pfaffian. Thus full saturation and singular fibers remain.
   The conditional source constant is exactly
   \(2\exp(32V_{\rm out}/g_{\rm last}^2)A_{\rm terminal}B_{\rm source}\).
   Intermediate normalized kernels preserve every contact and only
   enter the full-history probability on the right of equation (19).

5. The static-charge argument is restricted correctly to the original
   Wilson matrix and Wilson gauge action. There the exact thermal
   character insertion survives the signed mass continuation, while
   positivity of the physical and static thermal traces holds for
   \(m>-1\). The full external character is bounded by \(3^r\).
   This gives \(Z_{\rm static}/Z_{\rm physical}\le3^{r+1}\) on the
   stated finite-volume coupling/mass domain. No transfer theorem is
   inferred for a general repeated covariant reference.

The rendering error in the sign event of equation (8) was corrected
before the reviewed blob was frozen.

## Independently executed finite verification

The reviewer executed, with isolated imports and bytecode disabled:

    python3 -I -B continue45_sources/verify_signed_reference_kernel.py

The command passed. The script checks 4,096 external source labels in
each of three complete twelve-Majorana fibers, including every exact
zero coefficient. Their scalar Pfaffians are \(4,-1/2,0\), with positive
quadrature weights \(1/4,1/4,1/2\). The exact signed partition is \(7/8\)
and the absolute partition is \(9/8\). The two normalized outgoing
gauge densities are \(4/7\) and \(10/7\).

The zero-Pfaffian fiber contributes zero to the vacuum coefficient and
\(4/7\) to full normalized saturation. This explicitly checks why
average-sign control alone cannot replace the complete minor bound.

The execution is an exact auxiliary algebra test, not an SU(2) lattice
simulation or a verification of analytic uniformity. The general
reference theorem and its required constants are separately written,
pinned mathematical inputs.

## Scope and milestone assessment

The new statements concern the actual stated quadratic reference on
a fixed finite torus, uniformly in its free-family depth. The final
width stays fixed in the signed-kernel bound. Taking it equal to the
vanishing incoming coupling does not satisfy the displayed sufficient
condition automatically.

The positive outgoing scalar is the gauge marginal after all fermions
have been integrated. It is not the retained-fermion density's degree-zero
body, nor a proof of its global logarithm. The paper gives no bound
on an unverified generated interaction or original-source transport,
and no critical mass trajectory. The former source integration
requirements and all original C14/C15 criteria therefore remain open.

