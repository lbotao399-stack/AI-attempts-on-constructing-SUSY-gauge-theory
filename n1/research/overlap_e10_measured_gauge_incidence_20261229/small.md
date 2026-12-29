# Distant centered readings of small gauge stencils

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E10.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6929abb4da4672ed88fa1f91d3b05a13fc100805).

In this note extend [Trees (2)](trees.md)
to **all** gauge widths. Keep its nested
fermion list. Use the prescription below
for widths $h<u$ of Trees (1), including
one bond. The prescription is local in
the positions of the small stencils.
In particular it works at a fixed
cutoff with just one threshold, independent
of the list of other widths.

## 1. The extra incidence

Write one small gauge average as
$$
      Y=\sum_o c_o Y_o,\quad
      m_o=\mathbb E_0Y_o,\quad
      m=\sum_o c_o m_o,\qquad
      c_o=(ah)^4 f(ao).                                            \tag{1}
$$
Use the actual unmarked vacuum mean of
[Gauge (2)](../overlap_adjoint_20261205/overlap_reconstruction_gauge_dec27.md)
at the same cutoff. At every assignment
use
$$
                   m_o+G(o)(Y_o-m_o),                             \tag{2}
$$
where $G(o)$ is the product of the old
unpaired cut at $o$ over **all** final
microscopic positions. Multiply the
resulting test by all such factors before
the last differences as in Setting. In the
term with $m_o$ no factor is imposed by
this stencil. The difference from the
original at the site is
$-(1-G(o))(Y_o-m_o)$. This uses a genuine
small gauge incidence even if the
unpaired list is empty.

Use $E_<$ for these small averages, $E_\ge$
for the others and $\bar E_<$ for the
product of the means in (1). In the
comparison in Trees (2) use
$$
                \mathfrak m'_N=
                  \bar E_<\,W_*(P_N E_\ge\,dH).                   \tag{3}
$$
Then the error in (2) of Trees is at
most $C e^{-c y^{1/40}}$. The bound for
all nonempty unpaired lists remains
$C a^{1/4}$. The discrete measured factor
of Old contacts (4) may also be used,
with a change in $C,c$.

## 2. The centered estimate without graph factors

Here is the absolute estimate we need.
Use [Release §1](release.md) with a fixed
list of the small windows at mutually
unrestricted sites, with the required
gap from the microscopic positions. Let
one of these windows be **summed**, with
weights as in (1) supported at that gap,
in the form $Y-m$. Other windows may
be at fixed sites or summed with bounded
absolute mass. Then
$$
                    \|\nu(U;Y-m,\ldots)\|_{\rm TV}
                                  \le C e^{-c y^{1/40}}.          \tag{4}
$$
Fixed powers of $y$ in the envelopes are
allowed. A local invariant of bounded
fine radius with site weights $a^4$ is
also allowed. For tests with masks as in
(2), use the separated tensor expansion
of Trees §4, retaining the same site
weight in both terms of the centering.
The test at the summation site can be
arbitrary bounded deterministic data.
It is enough that the box containing
the sites have the gap. A finite box
partition supplies this form.

Take $\tau=1/100$ and $\delta<\tau$ in
Release §3. The first eligible level $r$
is **independent** of the summation index.
Expand (2) of Release in all the rows,
putting back the global bounded numbers.
Apply the signed comparison of Release
with the small windows at fixed sites.
Its $Ce^{-y^2}$ errors cover the site sums.
At fixed inspected levels, anchors and
outcomes of the first-clean decomposition,
all remaining indicators and pure actions
including Release (3) are independent of
the summation index. Thus sum $Y-m$ on
this one history before the absolute
estimate. This permits using (3) of
[Averages](../overlap_adjoint_20261205/overlap_breaking_multiple_averages_dec28.md)
when the total degree is at most $y^{1/20}$
and every $m_{s_i}\le\exp(y^{1/20})$.
Indeed that proof uses the projected
monomials prior to restoring their
coefficients and allows zero-degree
actions. Other bounded factors in (4)
can be dropped inside the absolute
integral. This calculation uses Gauge
(2) with $h\le y^8$ and no change of
the weight in the mean.

Take the geometric mean of that bound
and [Cuts (4)](../overlap_adjoint_20261205/overlap_breaking_multiple_cuts_dec28.md)
with the empty selection. Retain
$e^{-\mathcal S}$ and, if necessary,
increase the fixed cover reserve before
taking the geometric mean. The slot
factor $\max(1,h_s^k)$ fits the action
norm. This leaves the gain
$\exp(-c y^{1/5}\log y)$, sufficient for
(4), since the sum in Release §4 uses
only $e^{-\mathcal S}$, with the other
costs at most $\exp(C y^{1/100})$.

For larger total degree use Cuts (4)
directly, reserving its $2^{-k}$ from
the action bounds. For a level with
$m_{s_i}>\exp(y^{1/20})$ use the second
half of its failure budget. Indeed with
$r\le l<s_i$ a non-omitted level, the
failure there pays **also** $L_{l+1}$
by the same inequality of Release §4.
This gives
$$
                e^{-\mathcal S}\le
                   C y^C\,m_r/m_{s_i}.                            \tag{5}
$$
There are at most $p$ omitted levels
for $p$ actions. This proves the
required bound in those cases too,
including last leaves. With no actions
use Gauge (2) on the empty list.
This proves (4) without odd-charge
input for the high rows.

## 3. Restoring measured products without a gap in widths

In the expansion of (2) allow a fixed
number of centered small readings. The
numbers $m_o$ are uniformly bounded,
for example by the total mass of the
unmarked variation bound at fixed $t,d$.
In an unpaired term keep all these
readings on their individual fine
windows. They are gauge singlets, so
the forest averaging in Trees §3 is
unchanged. Keep occupied grid edges of
length $u$ that meet one of those
windows as additional short windows.
Their distance from the center is
$O(u)$ in fine units. For an axial
representative off this grid exclude
the windows as well in choosing the
unused stretch. For a nonaxial one
each such window meets at most a
bounded number of its macroscopic
ticks. All the windows left after
the removal are at the common gap
by (2) and the original unpaired
mask. The argument of Trees §4
now gives its same unpaired bound.

For no unpaired sites the following
count permits use of (4) **after**
graph removal. At fixed other placements
let $\mathcal D$ be the actual union of
the following run lists, before exposing
the $u$ grid.

* Include the occupied nested paths and
  larger gauge stencils, the entire slow
  grid of $W$, and the fixed polygons
  with their endpoint corrections.
* Include the lower chains from grid
  corners to the fixed polygon ends
  when needed. For the nonaxial paths
  one may count every tick here.

The total length is at most
$C M(1+y)^C$ in fine units. The same
bound holds for the number of vertices.
This follows by summing the actual paths,
not all edges of the width-$u$ grid.
There is no dependence of this list
on the centers of the small singlets.
For this count include also edges of
side $u$ touched by a run, or simply
increase the radius below by $C u$.

The sum of the absolute site weights of
**any one** small reading within $C u$
of this set is at most
$$
    C M(1+y)^C (1+u)^4 (au)^4
                   \le C'(1+y)^{C'} M^{-3}.                       \tag{6}
$$
This overcounts even very small widths.
On the union of these events use the
fixed-site argument of the preceding
paragraph with no unpaired sites.
The $C u$ neighborhoods of small
readings still have their physical gaps.
Any short interval retained next to a
window can be included there. All other
short intervals are removed by Trees §3.
Thus (6) times the bound of Release (1)
is negligible at the rate in (4).

Off these events the occupied products
are removed exactly as in Trees §3, to
arbitrary power. No short product remains
except the small readings themselves.
Those readings are invariant under
all the site rotations and no bond
of them is used on a selected long
stretch. The Haar factor now depends
only on the other placements. Restore
all the sites in (6) also in this
factored expression by Release (1).
There is then no dependence of the
graph removal on a small center.
Use (4) on one centered reading, keeping
every other window fixed and summing
its absolute weights afterwards. The
polynomial envelopes of the scalar
entries are absorbed by decreasing $c$.
This handles all terms with at least
one centered small reading. For the
others use Trees (2). This proves (3)
with its stated error.

Finally apply the estimate just proved
with $U$ empty and the empty exterior
reading. All masks are one and we have
the original measured coefficient.
[Old contacts (4)](../overlap_adjoint_20261205/overlap_breaking_multiple_contacts_dec28.md)
in this case compares the same measure
with its own $\mathfrak m_N$ at the
stated rate. Thus $\mathfrak m'_N$ and
$\mathfrak m_N$ differ by at most that
rate by the triangle inequality.
[Release (1)](release.md) with
$\eta<1/40$ and no windows pays for
multiplication by the unmeasured value,
with a smaller $c$. There is no need
to require two different lists to
select the same gap among their
width exponents.
