# Individual octet sites and the nearest-site sum

OpenAI Codex, 2027-01-01. Use [release](release.md),
[the single-site bounds](../../research/overlap_e08_same_source_coincidences_20261229/sites.md),
[the cycle count](../../research/overlap_e08_same_source_coincidences_20261229/count.md)
and [the smaller cover §§1–3](../../research/overlap_adjoint_20261205/overlap_coincident_marks_cover_dec26.md).
We include gauge averages with short connected walks
as individual sites.

## 1. One site before summing

Along with the windows in release take a fixed
number of additional sites $v_i$, of three types.

* $O$ is a centered fine letter with an equivariant
  local column of births §1.
* $E$ is a far-left adjoint with such a column.
* $C$ is a bounded gauge singlet minus its **own**
  unmarked vacuum mean. This includes a local
  contraction. Allow also a bounded Borel
  singlet supported on a connected walk of
  length at most $C y^{4/3}$ within that
  distance of the site, with bounded thickening.

Allow fixed polynomial envelopes in $y$.
All these sites have the physical gap of
release. Put $d_i$ equal to the nearest distance
in fine units to any other site or fixed
window center, floored at one. Include all
fine coordinates in those centers and one
additional deterministic center if necessary.
Require only a polynomial number of fixed
centers, chosen independently of the $v_i$.
Window and walk diameters are included in
the choice of the later polynomial separation.
At fixed assignment the bound, with $j$ other
assigned output columns, is
\[
 C_\epsilon M^{\epsilon-5j/2}
 \prod_{O}d_i^{-17/5}\prod_E\min(M^{-5/2},d_i^{-17/5})
                                 \prod_C d_i^{-14/5}.              \tag{1}
\]
The variation includes all window outcomes
and the full retained exterior vector.

For an isolated input, at any level $s$
with $H_s=M/m_s$, its total-root increment
and its remaining number cost
\[
 C_\epsilon M^\epsilon H_s^{-\sigma},
                 \qquad \sigma=17/5,\ 17/5,\ 14/5,
                                                                    \tag{2}
\]
respectively. For fixed stencils use ordinary
§1 including the held first integration and
the ordered adjoint on the raw list for $E$.
This input is an odd singlet including the
local frame and letter. After the first step
the estimate with no children uses the powers
$7/2,7/2,3$ there. Take $C_j L^{-1/10}\le1/2$
at late ratios. Absorb the first-step price
and lost ratio in $M^\epsilon$. For $C$
the total scalar already extracted minus
the true mean is minus the evaluation of the
remaining increment on the unmarked history.
The latter functional has bounded norm by
geometric contraction including extracted
scalars down to $t$ and common §4 there.
There is no individual odd number.

For the longer $C$ walks the following details
ensure a subpower cost. Use for this one
pure increment only the exponent
$\lambda_s=\min(2,2^{N-s}y^{-2/5})$ on
the ball cover. During the initial $O(\log y)$
steps until this reaches two, $y_s\ge y/2$
by orderstep (1). The ordinary vertices in
each of the two rooted sums have hit
$B\le y^{-1/2+1/40}$ with fixed spare exponents
by orderstep §2. Root the sum at the unique
occurrence. A vertex of cover $n$ there has
child price at most
$\exp(C(1+b_N)^4 B n)\le e^{\lambda_s n}$
by the exponential divisor on all other
occurrences and the rooted recursion of
changes §3. This applies at an omitted
cluster as well, since it is recorded
just once at restoration. The size and
derivative polynomials cost one more such
exponent and a polynomial in $1+1/\lambda_s$
by maximizing $x^b e^{-\lambda_s x}$ at
fixed powers $b$. Thus a fixed multiple
of $\lambda_s$ on the projected occurrence
suffices. A cover $n$ with $k$ slots and
added length $l'$ projects with cost
$C_j(1+n/L+k+l'/b_{s-1})$. The factor
on $n/L$ fits $\lambda_s n$ at the initial
end, and the others fit the slot and path
reserves of inspection §2. All other inputs
keep their original exponents. This costs
a fixed polynomial in $y$ per step by the
real Gaussian derivative bound with only
six derivatives and two moments. The
order of a differentiated unmarked input
is unchanged.

For the first push query the entire walk
on the tree slice. Use the same sector
decisions as in components §4 and take
all regular non-tree arguments in the
one real marginal. Hard arguments use
their actual values. The singlet loses
the slice frames. The additional smooth
protectors are bounded by one with at
most six differentiated factors. The
Gaussian change of variables and its
inverse Haar factors cancel as in release
§1. Every tail decision comes from the
original calls with their own gains.
There is no subset expansion of the
arguments of a Borel function. The walk
including its tree and chart neighborhoods
requires at most $C'_j(1+y^{4/3}/b_N)$ balls
by cutting the walk into lengths $b_N$.
Consequently its initial price is
\[
       C'_j y^C\exp(C'_j y^{-2/5}(1+y^{4/3}/b_N)).
\]
Since $4/3-2/5=14/15$, this price times
the initial polynomial losses and the
missed scale ratios is $M^{o(1)}$.
Use the full cover exponent with the
fixed output reserve at a release after
these first steps. If the proposed release
is earlier than that, leave the bounded
site as a fine window instead, losing only
$M^{o(1)}$ on (2) in that case.

## 2. Distinct cuts

For $E$ use an assigned adjoint whenever
the first argument of the minimum in (1)
is smaller. Move it only past assigned
adjoints, with their permutation sign.
For the other sites take the coarsest
$s_i\ge r$ with $d_i/H_{s_i}>C D$ for
the large polynomial of release. Use $N$
if none qualifies. Then
\[
 H_{s_i}^{-\sigma}\le C(m_r y^B)^\sigma d_i^{-\sigma}
\]
for a fixed $B$ by the preceding failed
inequality or $d_i\le C_d M$ at $r$.
The short initial interval exception of
§1 costs only another $M^{o(1)}$ here.

Use the first clean level from $s_i$ for
each site as in release §2, with its own
ball on its ancestor chain. Keep the
physical tuple as **one** group on its
original refinement. Perform signed
replacements from fine to coarse, with
independent variables for all labels.
All groups have the required separation
at their own successful cuts. For a site
this follows by eligibility against every
other original position, even if that
position never releases. An already
inserted action or inspection projects
within a polynomial distance of its
original site, covered by choosing $D$
last. For the physical group use the
physical gap. The same group's preceding
failures are strictly coarser. Thus each
mixed deletion has the spare cover of
release §2 at extraction. Earlier actions
are allowed in this signed comparison:
at its cut each is the regular increment
or number of the removed labels in the
projected exterior algebra, with their
original tiny radii and the short support.
When the other groups are absent this
admits exactly the pure values in §1.
This procedure compares successive actual
histories. In the signed calculation for
a long walk use the full exponents with
tiny radii, reserving the decreased
exponents just for (2).

Apply inspection §3 to the resulting actions,
using (2) at the successful level $l_i$.
A last leaf can use the same bound at $N$
by the pointwise value estimate, placing
any final adjoints still on the far left.
The factors between $s_i$ and $l_i$ cost
$\prod_{s_i\le l<l_i}L_{l+1}^\sigma$.
At every level of such growth or refinement
there is a required failure. Retain one of
them, omitting only the bounded number
of levels of actions. Inspection (1) pays
all these powers and the tuple growth in
release §2. Summing the polynomially many
choices of stop, then using smaller losses
in (2), proves (1).

## 3. Counting, including ties

Sum first with site weights $a^{5/2}$ on
$O$, $a^{3/2}$ on $E$ and $a^4$ on $C$,
$a=a_N$, up to polynomials in $y$. Use
a nearest-neighbor arrow and a dyadic
distance $R_i$ for each variable, with a
fixed tie rule. There are polynomially
many such choices since $\log M=O(y)$.
With target fixed the count is $C R_i^4$
bounded by $C' M^2 R_i^2$. On a cycle
of $b\ge2$ all distances agree, since
one could choose the preceding site.
Even at zero distance the count is bounded
by $C M^4 R^{4(b-1)}\le C'(M^2 R^2)^b$.
Use these estimates with (1). For
$\theta=\log_M R$ the three site exponents
are bounded by
\[
 -1/2-7\theta/5,\quad
 1/2+2\theta-\max(5/2,17\theta/5),\quad
 -2-4\theta/5 .
\]
The second has maximum $-9/17$ at $25/34$.
Thus if the counts are $u,v,c$ the
assignment sum costs at most
$C_\epsilon M^{\epsilon-5j/2-u/2-9v/17-2c}$.
This includes a single centered gauge
average on any of the indicated short
walks at widths polynomial in $y$, since
its site weight is at most $a^4$ times
such a polynomial. In this case one
can even retain the individual sites
of the gauge sum.
