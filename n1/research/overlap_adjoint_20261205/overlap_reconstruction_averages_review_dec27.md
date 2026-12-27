# Independent review of gauge averages beside the microscopic Ward row

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Averages (1)–(6)](overlap_reconstruction_averages_dec27.md)
under its cited hypotheses**, working-tree blob
**1f1bea2ee7e6304f2bd9331ce4772bb3f89e8c82**.
I checked all 17 local pins against Gauge, Release, Mixed,
Block, Flags and main **39c19ddedf180105a3d7aa770bd7a7f7a1dfe9a5**,
and November PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
I also reviewed the five working-tree inputs.

Use the selected massless adjoint SU(2) Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, smooth collar,
trivial center, zero angle, positive exponent, fixed orientation,
all saturations and the original vacuum denominator.

## Where the average can be summed first

The $b+1$ open intervals used to choose $B$ in §1 are
disjoint. The constants can be maximized over this finite
list. For the scale test $T=\exp(y^{1/40})$ retain the
singleton estimate of [Release (2)](overlap_reconstruction_release_dec27.md)
with loss $1/100$. This loss is used only in that estimate.
In the separation argument $D=\lceil y^{K+2}\rceil$ suffices,
since $K>P+3$ and the distance and clean-ball costs after
restoring the radii are bounded by
$$
 C e^{(1+|I|)y^P}
   \left(y e^{-cD/b_N}+e^{-c y^K/b_s}\right)\le C e^{-y^2}.
$$
Here $|I|$ counts the other windows in Release. The ratio
$L_{l+1}^4 e^{-S_l^{3/2}}\le1/2$ holds already at $r_0$
because $x_l\ge c y^{1/40}$. After $r_0$ only children
of the distance exclusions can first become eligible.
Their polynomial count and the never eligible leaves use
$m_s^{-9/10}$, giving (3), including the endpoint treatment
of Release §4.

Fix a site at $r_0$ and all other gauge locations.
Its eligibility restricts the numerical weights $f_j(av)$
of Widths (1) by the same indicator on the site term and
on its vacuum mean. With the restricted weights the centered
quantity is exactly
$$
 (ah)^4
 \sum_{\substack{v\in\Lambda_k\\\mathrm{eligible\ grid\ sites}}}
 f_j(av)\big(Y_{j,v}-\mathbb E_0Y_{j,v}\big)
$$
in the width notation of Widths. Eligibility persists on
the children. Along a given descent the failed balls and
the final clean ball depend only on that ancestry.
The pure regular action is the coefficient with the other
sources set to zero. Thus it too is independent of $v$.
After the signed replacement the sum above can be formed
on the original histories. Dropping the inspection tests
inside Gauge (2) imposes no conditioning on this average.

For degree $k$ in Averages §2, Mixed (2) keeps the full
$2^{-k}$ and both failure powers. At low degree Block §3
gives numerical row majorants before applying Gauge (2)
to the individual words. One geometric mean keeps
$e^{-\mathcal S}$ and leaves the respective powers
$$
 1/2-7/5=-9/10,\qquad 1/2-7/10=-1/5 .
$$
The cover and slot factors are paid in Release (2).
The initial factor $T^4$ is absorbed by $2^{-y^{1/20}}$
or the gain $e^{-c y^{1/5}\log y}$. This proves the
comparison with the product of the individual means.

## The graph and the rotations

The four- and six-run entries use fixed positive physical
widths with a common ternary origin by
[Graphs §1](overlap_division_graphs_dec25.md) and
[Contacts §1](overlap_spectrum_contacts_dec25.md).
Their surviving straight connectors therefore have endpoints
on the finer grid of side $h'$ eventually. The divisibilities
$h'\mid h\mid H_t$ also fix the output and $A$ under
rotations off those vertices.

Each upper tree connection adds at most $C_d(1+y)$ straight
runs by Table §2. A parallel run excludes only boundedly many
of the distinct lifted transverse values of a nonaxial
representative. The full width-$h$ grid excludes at most
$C(1+y^3)$. A nonaxial representative still has an unused
interior run. The window exclusions on a straight stretch
cost at most $C y^B$ for $B\ge8$. Its remaining pieces include
a stretch of length $\lceil y^6\rceil$ in the long case
of §3. The complement in Source §2 can be chosen term by
term, followed by projection to the same arguments. The
remaining marginal is the full covariant sum.

On a grid line each width-$h'$ edge has at most one extra
fixed interior vertex eventually. Since $h'>2D_0'$, at
most one of its pieces can be short. Rotating at its free
end fixes all remaining products. An off-line fixed endpoint
likewise removes its remaining descent. Intervals with shared
bonds are first resolved into identical arguments with
inversion on reversal. The polynomial count in $M$ is paid
by increasing the power in Source §2.

Off the fixed chain, endpoint rotations integrate the forest
from the leaves. Along the chain the successive internal
rotations leave its ordered product fixed, determining one
edge after the other edges have been integrated. This holds
for every repeated occurrence in the whole coefficient.
The same averaging under microscopic Haar therefore gives
the same multiplier. At each pair of widths the numerical
site envelope is bounded by the two counting norms multiplied
together. The square budgets and the width count give at most
polynomial cost in $y$. The birth weight
$a(\min(h,h')-1)/2$ in the two birth widths is bounded by
$d/2$. The integrated absolute coefficient has a uniform
bound by Sewing §4. These are separate bounds used before
and after (6).

For a remaining width $u<h$ the Haar standard deviation
is at most $C_d(au)^2\le 9C_d y^{-6}$. Source §2 compares
its first moment with the original vacuum mean. The selected
limit on $W_0$ uses exactly the fixed data, regularity and
sequence choices of Schedule §§1 and 3. It gives no convergence
assertion for arbitrary moving Borel tests or moving vectors
in a counting ball.

I checked 351 exact restricted-weight sums and 32,854 ternary
edge subdivisions. In the eight-element quaternion subgroup
of SU(2), 12,288 assignments of internal and branch rotations
gave a bijection onto the free edges at fixed chain product.
These finite checks supplement the argument above. This
acceptance covers the stated multiplier comparison only.
It does not prove all of E07.2 or a spectral gap.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
