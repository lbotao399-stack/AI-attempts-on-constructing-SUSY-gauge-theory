# One projected slot in an arbitrary retained word

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. XuGap U1.U08, U1.U09 and adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **0e9f38562594c3a9f8cc610157f296efaf240a95**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturations and one original signed vacuum division. Use the
almost-every-coupling and zero-energy selections of the increasing
schedule. Take the cutoff limit at fixed selected period before the
period limit. Assume the hypotheses of the cited adjoint results,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Defect §1](critical_defect_dec28.md)
  **2f4ac0f231810610220c408b37a45c2804b0dd13**.
* [Edges (1)–(5)](../overlap_adjoint_20261205/overlap_window_edges_dec28.md)
  **075f21161c9518960b90aede9aac5b3ad52c527c**.
* [Probe (1), (3)–(4)](../overlap_adjoint_20261205/overlap_window_probe_dec28.md)
  **90621c1d3cae139592526bc8cb0ccfd48105dca5**.
* [Measured (1)](../overlap_adjoint_20261205/overlap_window_measured_dec28.md)
  **c0cbf87df7ad44c92be9fb75138ccce1c4e0abba**.
* [Retained (1)](../overlap_adjoint_20261205/overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Sharp §1](../mass_gap_d01_original_critical_log_source_and_borel_20261229/D01-actual-probe-sharp-unmarked-mass-and-Holder-height-concentration-dec28.md)
  **757f8847f90e2da77cedea5cb080487a1c22673c**.
* [Adaptive §§1–2](../mass_gap_d01_ultrasoft_inverse_observer_scope_dec29/D01-original-adaptive-Gram-bad-output-removal-via-single-Probe-dec28.md)
  **b295aafcdeaaaf3598c178578f2b728a4853d0b4**.

## 1. A signed count at one height

Assume the definitions, bounds and order of choices of Defect §1.
Use the undivided centered word $W$ and full ket $\mathcal W_s$
of Probe §1. We keep any fixed number of ordinary unprojected
retained slots. No hypothesis on their number relative to the kernel
is needed. Write $R=(l_1,\ldots,l_n)$, with each $l_i$ a chiral
row obtained from $B$ by output coefficients of bounded norm.
Allow bounded measurable coefficients on each history at the held
reference. Write $\sigma_i$ for chirality and $R_{i,c}$ for replacing
just the row $l_i$ by $l_i E_c$.

For every chiral row $f$ of sign $\sigma$ and every $c>0$,
$$
            W(R,fE_c)=-\sigma\sum_i\sigma_i W(R_{i,c},f).           \tag{1}
$$
To prove it expand the identity in all slots into whole spectral
projections. On a projected list the signed number of slots of
height $c$ is zero whenever the word is nonzero. Indeed only the
compulsory form uses zero slots and each positive pair at this
height is mixed by Edges (1). Summing the signed number times the
word over all assignments gives zero and by multilinearity gives
(1) in the original order. The identity includes repeated values
and vanishing strata. It would fail for a count of the compulsory
slots, which can be all of one chirality. It is used on the
**centered** word because the bare charge contact is even in
chirality.

Put $\Lambda=P_s(\varnothing)$,
$M=\sum_e P_s(e)$ and
$$
 E=\Big(\sum_i\|\mathcal W_s(i)\|^2\Big)^{1/2},
 \qquad E_f=\Big(\sum_i\|\mathcal W_s(f,i)\|^2\Big)^{1/2},
$$
where now $i$ runs through all complex microscopic coordinates.
Retained (1), Defect (1) and Probe (4) give
$$
 \|\mathcal W_s(\varnothing)\|=\Lambda,\quad E^2=2\Lambda M,\quad
 [\Lambda]+q[M]+\sqrt q[E]\le C,\quad
 [\|\mathcal W_s(f)\|]+\sqrt q[E_f]\le\epsilon_N                   \tag{2}
$$
in the last estimate for every chiral row $f$ of $F$, also for a
bounded combination within one chirality. The first two identities
are at one draw. The integrated bound uses Cauchy in the original
brackets and the **sharp** unmarked estimate.

## 2. Removing the comparison error on the projected slot

For any row $u$, orthogonal Cauchy gives the pointwise bound
$$
 \sum_{c\ge0}\|\mathcal W_s(uE_c)\|\le\|u\| E.                       \tag{3}
$$
Indeed write the coefficient array with microscopic index $i$.
For each height first use Cauchy between the projected row and the
array projected on this index. Sum using orthogonality, including
the zero projection. This works verbatim with an additional fixed
first argument $f$ and $E_f$ instead of $E$.

Apply (1) to each component of $\mathcal W_s(fE_c)$ for a discrepancy
row $f$. Move $f$ and the projected row in each term on the right
to the front, with signs of modulus one. The other rows are
unprojected output coordinates. Thus for a fixed component the
sum of absolute values over $c>0$ is bounded by
$\sum_i\|l_i\| E_f\le\sqrt q\,P_N E_f$, by (3) with first argument.
The finite number of output components at $s$ only changes the
constant. The zero-height contribution is bounded by
$\|\mathcal W_s(f)\|$ plus the sum for positive heights, since all
heights sum to the identity. It follows by (2) that
$$
     \left[\sum_{c\ge0}\|\mathcal W_s(fE_c)\|\right]\le\epsilon_N.  \tag{4}
$$
This also holds for a single chiral measured ordinary row for
which Measured (1) supplies the final bound of (2). There are
no other measured slots in this assertion. Directly inserting
a projector in the original unmasked propagation estimate would
require an extra hypothesis. Formula (1) transfers the projector
to an actual output coordinate before using that estimate.

Write $u$ for a selected row of $B$ or a bounded linear combination,
and $u_t$ for its counterpart on $T$. Applying (3) to $u_t$ and
(4) to $u-u_t$, splitting chiralities as appropriate, yields
$$
       \left[\sum_{c\ge0}\|\mathcal W_s(uE_c)\|\right]
                                 \le C x^{\eta/2}.                  \tag{5}
$$
This controls **one specified slot** against any remaining
unprojected ordinary retained word, with the sum of absolute values
over heights taken before the integral.

## 3. The price of a high contraction

Let $b>0$ with $q/b\le P_N$ and take $0\le w_c\le v_b(c)=\min(1,c/b)$.
The following estimate will also be used with a second independently
projected slot. For a discrepancy row $f$, or a measured row as in
(4), and any row $l$ of norm at most $\sqrt q P_N$, write
$D=\sum_{c>0} w_c |A_c(f,l)|$. Then
$$
     D\le P_N,\qquad [\Lambda D]\le\epsilon_N,\qquad
     [\sqrt q\, E D]\le\epsilon_N .                                 \tag{6}
$$
The first bound is Edges (4) with the stated row costs. For the
second use Edges (5) with each ordered subset of the $B$ coordinates
as its unprojected word. The cost of the moving threshold there is
at most $a/b\le P_N$ in units of its fixed $a$ cutoff, since
$w_c\le\max(1,a/b)\min(1,c/a)$. Summing the absolute values over
the fixed output controls $\Lambda$ by (2). The last estimate now
follows from
$$
     [\sqrt q\, E D]\le \sqrt{2[\Lambda D^2]\,q[M]},
     \qquad [\Lambda D^2]\le P_N[\Lambda D].
$$
No pointwise smallness of a discrepancy row relative to its
comparison is assumed.

For $u$ as in (5) expand only the projected positive endpoint in
each component of $\mathcal W_s(uE_c)$. It must pair with a row
of $B$, leaving an uncut component of modulus at most $\Lambda$.
The sum of absolute contractions with weights $w_c$ permits
replacement of both endpoints on that pair by their $T$ rows
by (6), since the difference telescopes with one discrepancy
endpoint. The remaining contraction sum is at most $C q x^\eta/b$
pointwise. Thus
$$
 \left[\sum_{c>0}w_c\|\mathcal W_s(uE_c)\|\right]
                   \le C x^\eta q/b+\epsilon_N .                   \tag{7}
$$
The same argument holds for $u_t$. These estimates have no
spectral cardinality cost and no division by a singular vacuum.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
