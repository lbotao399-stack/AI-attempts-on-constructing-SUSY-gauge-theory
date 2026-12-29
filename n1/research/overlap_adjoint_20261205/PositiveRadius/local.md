# Summed local rows in the presence of fixed coordinates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2 with C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input 9e1d4f5f01d42c6e158c5bd5df8c0705ab383d42](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/9e1d4f5f01d42c6e158c5bd5df8c0705ab383d42).

Use [Law (1)–(8)](law.md) and the original physical
rows of [Local §1](../overlap_spectrum_local_dec25.md).
For $b$ rows let $i$ be the number with site entries
$a^{5/2}h_v^T$, where $h_v$ is an equivariant local column
on the prescribed stencil, bounded by $C(1+y)^C$.
The other $b-i$ rows are individual unscaled microscopic
coordinates at arbitrary sites. The local profiles may
be set to zero on any deterministic subsets of sites.
These subsets can depend on all the fixed coordinate
locations. The estimate is
$$
        [\|T^m_{I,t}\|]_m
     \le K_t' [P_N(1+b)^2]^b a^{2i/5}.                            \tag{1}
$$
As in [Hybrid §1](../overlap_spectrum_hybrid_dec25.md)
no continuity in a local polar frame is needed.
The right side is independent of the number of
disconnected components of the deterministic subsets.

Apply Law (3). In each nonnegative paired reading
dominate every fixed color by the corresponding summed
signed bilinear, including coincident rows. Leave the
local rows and partners summed over their positions.
At most $2i$ odd directions occur. Give them radii
$a^{-2/5}/(1+b)$ each, and give each of the fixed
bilinears radius $1/[Q_0(1+b)]$ for a sufficiently
large polynomial $Q_0$. The odd cost per raw anchor
before its first-step polynomial is at most
$2 a^{21/10}$. The initial sum over anchors of the
fixed site costs is at most $1/Q_0$.

### Local directions alone with the uniform mass

Work first with the fixed bilinears off. At $r$ integrations
let $D_r$ be the per-anchor cost of terms with at least
one local direction. Write $B_r$ for the part with at
least two. Include a newly extracted scalar at its step
only. Both costs sum all mass degrees as in Law (5).
For a polynomial $Q$ independent of $b$,
$$
 D_r\le Q a^{21/10} l^{6r/5},\qquad
 B_r\le Q^3 a^{21/5}l^{12r/5}.                                     \tag{2}
$$
At the first step use Local (1), with the mass on its
raw even list at the actual per-site cost $C a\rho$.
For a term with a specified minimum of one or two odd
occurrences take the corresponding power of the odd
allowance before summing the remaining geometric series.
This costs a fixed power of $1+y$ per displayed bound.
All $X$ entries are on the same raw list. Local §1
holds the actual link arguments of a Borel column in
the first step. It differentiates no rank test and uses
the actual supplying set at a failure.

At later steps use [Connected (2)–(3)](../overlap_division_connected_dec24.md).
When only one incoming occurrence contains local directions,
the others are pure mass terms. Their additional multiplier
is at most $P_N\rho a_{n-r+1}$ by the derivative of
the geometric bound and Law (5). Combined with the
linear $Cl$ this costs at most $l^{6/5}/2$, by choosing
the ratio and then the delay. Two or more inputs
containing local directions cost at most $P_N D_{r-1}^2$
for either bound. Since
$a^{21/10}l^{6r/5}\le C a^{9/10}$, the nonlinear
term fits the second half of the first bound, and one
extra $Q$ in the second covers its forcing. This proves
(2) at all depths. The first local degree is odd, so
every scalar uses at least two such directions, also
at positive mass. The sum of all these numerical costs is
at most
$$
 Q^3 d^4 a^{1/5}
       \sum_{\substack{r\ge1\\\mathrm{integration\ steps}}}
                 l^{-8r/5}
       =\frac{Q^3d^4a^{1/5}}{l^{8/5}-1}.
$$
The remaining cost $V_t D_{n-t}$ goes to zero too.

### Terms containing at least one fixed bilinear

For these take the **sum** over anchors, called $A_r$,
including newly extracted numerical terms. The
distinguished first-step estimate of Local (1) gives
$A_1\le Q'/Q_0$ for another polynomial $Q'$ independent
of $Q_0$, once $Q_0$ dominates the first-step prices.
For each subsequent step, root the multilinear sum
at an occurrence carrying a fixed bilinear, keeping
the sum over its anchors and using the per-anchor
estimate on the rest. One does not count $l^4$
possible child locations a second time. By
[Linear (1)](../overlap_division_linear_dec24.md)
the larger of the two single-anchor multipliers is
$Cl^{-3}$. Thus
$$
 A_r\le \{Cl^{-3}+P_N(D_{r-1}+H_{n-r+1}+A_{r-1})\} A_{r-1}.
$$
Here the differentiated geometric majorant allows
each choice of distinguished occurrence. Taking
$Q_0$ sufficiently large gives multiplier at most
$1/2$, by induction. This includes the otherwise
dangerous extraction on a single fixed bilinear
and a mass, since no growing spatial radius is
used here. Its total cost needs no volume multiplier.

At $t$ apply the packing and regular exponential
bounds of Law §3 and the complete-line row. Undoing
radii for a subset having $i'$ local and $j'$
fixed rows costs
$$
         [(1+b)a^{2/5}]^{2i'}[Q_0(1+b)]^{j'} .
$$
The square roots for the two complementary subsets
give $a^{2i/5}$, and the choice of subsets and
chiralities costs at most $4^b$. This proves (1).
Allowing local masks that depend on the fixed
coordinate **locations** used only the initial
absolute budget. Gauge-dependent selections outside
the specified stencils are excluded.
