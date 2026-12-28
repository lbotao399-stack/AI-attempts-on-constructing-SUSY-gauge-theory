# Independent review of the finite elementary contact operation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 28 December 2026 UTC.

**Accept [the finite operation (1)–(8)](overlap_local_ward_incidence_dec28.md)**
at working-tree blob **39dcf4cad175eddb0bda9a7dcb317680d38b5183**.
I verified its 19 local pins against main
**3854b445723dc42df7d2602ccdbc5ff6c3feaca7**
and November PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
Section and formula names below follow that note.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.

## Ordered extraction

At fixed links and shared draws, Contacts (1) cancels the
equation square on the combined list. OriginalBlock (2) then
loses the centered output half form and its cross with the
physical slots. Hits (5) removes the physical self form even
for the cubic. For the equation source $\xi$, row matrix $F$,
charge matrix $C$ and physical source $\theta$,
$$
   \xi^T F C^{-1}\theta
       =-\theta^T(C^{-1})^T F^T\xi
       =\theta^T C^{-1}F^T\xi.
$$
This gives (1)–(2), including the ordinary half form in
(1) as in Nested (2). The shared birth form stays there too.
Saturation (1) uses the actual argument of the occupied
polynomial in (2). Inserting a shifted column may change
that argument. Every compulsory pair still requires its
two entries from that polynomial.

In the three-slot extraction let $e_i$ be the odd shifts
of §3. In the order of subsets
$\varnothing,1,2,3,12,13,23,123$ the signs are
$$
             (+,+,-,+,-,+,-,-).
$$
Moving the shifts past the remaining physical sources
takes two transpositions for one or two shifts. Ordering
the selected physical sources with the complementary
ones supplies the shuffle sign. The shifts within
the exponential itself supply one further minus for
a pair and three for a triple. The resulting single
equation hit on the cubic is the operator
$$
           e_1\Phi_{23}-e_2\Phi_{13}+e_3\Phi_{12}
$$
with the original operator coefficient of Super (9).
The ordered two-slot coefficients $\Phi_{ij}$ retain
their full physical mass projections.
Super (9a) and the output incidence in (2) remain
separate. For the triple the operator sign relative to
one slot cancels the last minus, yielding Incidence (1)
on the overlap row, with the opposite sign on the gauge
equation by Remainder (7).

## Inverse and support

Hold fixed every fine site $v_i$ of the labels in $A$
from (2). For a designated subset $B$ the permutation of
its left derivatives to the front is undone in $K_B$.
Splitting off a disjoint set next and restoring order
gives the same insertion as splitting off the union.
This follows because the signs of the two shuffles
multiply to the sign of the composite permutation.
In particular all placements of an ordinary source,
including those inside the occupied polynomial, have
to be kept. The scalar factor (1) uses its original
coefficient on the complement.

For the polarized copies of one fixed summand, taking
the entry $B$ of (4) multiplies the summand by
$$
       \prod_{\substack{i\in A\setminus B\\
                        \mathrm{remaining\ slots}}}
         \big(1-\eta_E((av_i-x)/a_q)\big)
$$
with the close function of §2. This proves (3) at
$B=\varnothing$. For **arbitrary** entries of the array,
either composition (4)–(5) has coefficient on
$K_{B\cup J}$ for $J\subseteq A\setminus B$ equal to
$$
    \left(\prod_{\substack{i\in J\\\mathrm{added\ slots}}}
           \eta_E((av_i-x)/a_q)\right)
    \sum_{\substack{L\subseteq J\\\mathrm{subsets}}}(-1)^{|L|}
       =\mathbf1_{\{J=\varnothing\}} .
$$
This includes the case where the factor in (3) vanishes
at the root of (7). Only inverse terms containing that
root slot can then contribute. A single completed entry
cannot recover the array.

Compact support restricts every added site simultaneously,
with the original spin lifts and unchanged transports.
The radius about $x$ is $C a_q$ before differencing and
at most $C a_q+a$ for the shifted terms. This gives no
restriction on a distant corner of the same cell.
The empty unpaired list is unchanged.

## Ward identity

At cutoffs where the coefficients of Limits (1) are
defined, the two current components summed over the
six parts are, by Approx §4,
$$
  -r_N\left(\frac{\hat u_1-\hat u_2/2}{k_1}-1\right)
    =r_N-1,\qquad
  -\frac{k_1}{\hat u_2}\frac{\hat u_2}{k_1}=-1 .
$$
Subtracting the variation leaves $r_N J_N^\sharp$.
Rows (1) leaves $-Z_N O_1$ on the other side.
Their equality on the positive central derivative
follows from Matrix (1) and the skew transpose of the
difference with both spin transitions. At fixed sites
the difference acts on the entire test $G\varphi$.
Subtracting $G\partial^c_\mu\varphi$ gives precisely (8).
Shifting the designated sites in that step would
produce a different identity.

Apply Order (2) to the original coefficient including
the joint conditional law. Approx (11) cancels the
trace and open kernel when converting the raw cubic.
The mutual centering change is the same incident
difference on both sides as in Absolute §4.
The new operation is on the resulting coefficients.
No derivative of an isolated Borel frame or product
of two distributional derivatives occurs. The link
velocity in Absolute (10) is preserved.

Exact checks included 695483 ordered splits through
seven labels, 9841 successive disjoint extractions,
29523 subset matrix entries and 6132 restored array
entries through eight labels, 72 shift cases, 2432
self-conversion entries and 6048 central-difference
tests with periodic and antiperiodic transitions.
These finite checks supplement the argument. The
acceptance concerns the extended finite prescription
only. No convergence of separate bare contacts or
spectral gap follows.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
