# Conditional local comparison at a signed Wilson mass

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana B08.5, C14, C18, D01, D04 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the signed cube and mass](wilson_clover_target_dec23.md)
through **762e7ed41dbb941681bafc487ff710397a359d17**.
Write $p$ for its original Pfaffian including division,
$d\mu_{\rm g}$ for its unnormalized gauge weight including
probability Haar, $Z_1=\int p\,d\mu_{\rm g}$.

## 1. The local estimate

Partition the torus as in [subdivision (1)–(2)](wilson_subdivision_form_dec23.md)
into boxes of side lengths in $[R,2R]$, $R=\lfloor1/g\rfloor$.
Choose a rectangular tile consisting of whole such boxes,
with each side between $n$ and $2n$, $n$ of order $1/a$.
Put the compact test support and its fixed physical margin
inside it. With a sufficiently large fixed physical period
this is possible by taking the smallest union containing
a prescribed cube. The positions of the seams may be moved
outside by signed conjugation. Let $V_T$ be the tile volume
in sites and $\mathbb P_{{\rm g},T}$ the pure Wilson probability
on the internal bonds with just the internal plaquettes.

Write $G$ for passage of **all** subdivision boxes and
$\epsilon=g^{1/6}$. Let $H$ be any nonnegative measurable
function of the internal bonds. For sufficiently small $a$,
with $L=\lfloor\beta^{1/12}\rfloor$ and $\ell=1+\log\beta$,
$$
 \boxed{\begin{aligned}
 \frac{1}{Z_1}\int_G p H\,d\mu_{\rm g}
    &\le C\exp(C V_T\ell/L)
         \left(\mathbb E_{{\rm g},T}H^2\right)^{1/2},\\
 \frac{1}{Z_1}\int_{G^c}|p|\,d\mu_{\rm g}
    &\le C\delta_N,\qquad
       \delta_N=N^4\exp(-c\epsilon^{-176/9}).
 \end{aligned}}                                                     \tag{1}
$$
No cost proportional to $N^4/V_T$ occurs in the first
estimate. The second comes from [signed (4)–(5)](wilson_subdivision_signed_dec23.md),
including removal of the shift. We use the original signs
only after allowing for this second term.

## 2. Shift only the tile

Fix the exterior bonds, including crossing bonds, such that
all subdivision boxes outside the tile pass. Regardless of
interior links, put $h_0$ on the tile sites in addition to
$m$, leaving the exterior mass unchanged. For its Pfaffian
$p_T$ the cited signed (4) gives
$$
 p_T>0,\qquad
 \|(D_W(m)+h_0 P_T)^{-1}\|\le4/d,\qquad
 \|P'(D_W(m)+h_0 P_T)^{-1}P'\|_{\rm tr}\le C\epsilon^{-2}v'
                                                                    \tag{2}
$$
for a projection $P'$ on any $v'$ sites, and $P_T$ on the
tile. This is the comparison there with the covering set
of all tile boxes, which may include passing boxes. On
$G$ the same estimates hold with no shift. The determinant
bound $|\det(1+A)|\le e^{\|A\|_{\rm tr}}$ in both directions
therefore gives
$$
             |\log(p/p_T)|\le Cg^2\epsilon^{-2}V_T
                             \qquad\text{on }G .                   \tag{3}
$$
Under $p_T$ times the true conditional gauge weight, the
conditional probability of passage of the whole tile is
at least $1/2$. Indeed (2) gives the one-bond log derivative
bound $C\epsilon^{-2}$ on the two endpoints for every
configuration. Conditioning also on the other tile boxes
leaves the same bound. Subdivision (2) and a union bound
cost at most $N^4\exp(-c\epsilon^{40/9}R^4)$, which tends
to zero. Passage of the exterior is fixed, since the
tests use only internal bonds in each subdivision box.

Thus conditional expectations restricted and normalized
on $G$ are bounded by those under the positive shifted
conditional times $2\exp(Cg^2\epsilon^{-2}V_T)$.
Restoring exterior integration against the positive weight
on $G$ costs $\int_G p\,d\mu_{\rm g}/Z_1\le 1+C\delta_N$.
This step uses no conditional probability for a signed measure.

## 3. The price of an internal gauge change

For comparing $p_T$ at two interiors, changing $J$ internal
bonds arbitrarily costs at most $C J\ell$ in the logarithm.
Indeed the hopping difference has rank at most $24J$ and
operator norm bounded by an absolute constant by summing
the eight directional shifts. Apply (2) in both directions
to the ratio of determinants, whose nonidentity perturbation
has the same rank and norm at most $C/d$. Take the square
root of its absolute value. For a single link we have also
the bound $C\epsilon^{-2}$ times its geodesic distance by
differentiation.

Partition the tile again into boxes with sides between $L$
and $2L$. In each take the increasing-axis tree of
[the open charts §2](../joint65_20261211/creutz_response_dec12.md).
Set rotations to identity on all sites incident to links
crossing out of the tile. One may discard from this tree
procedure every box meeting the exterior boundary.
Those boxes have at most $C V_T L/n$ sites in total.
Gauge transformation on the remaining disjoint trees
does not change $p_T$ and changes no fixed exterior link.
All bonds between these small boxes and all bonds of the
discarded boxes can be set to identity at cost
$$
                      C V_T(1/L+L/n)\ell
$$
using the rank bound. This argument only compares integrands.

In a remaining box of volume $v$ denote the sum of its
plaquette deficits by $E_Q$. In the tree gauge each bond
has distance to identity at most $C\sqrt{L E_Q}$.
Indeed sorting the return path uses at most $6L$ faces
with bounded multiplicity, the chord of a product is
bounded by the sum of its chords, and each geodesic distance
is at most $\pi/2$ times the chord. This requires no
small-field restriction. Thus setting all its bonds to
identity costs at most $C\epsilon^{-2}v\sqrt{L E_Q}$.
Completing the square gives
$$
 C\epsilon^{-2}v\sqrt{L E_Q}
  \le \frac{\beta E_Q}{L}
       +C\frac{\epsilon^{-4}v L^2}{\beta}\,v
  \le \frac{\beta E_Q}{L}+C v/L .
$$
Here $v\le16L^4$ and $\epsilon^{-4}L^6/\beta\le C\beta^{-1/6}$.
With $p_T(1)$ evaluated at the same fixed exterior and
identity interior, and $E_T$ the sum of internal tile
deficits, we have proved
$$
         |\log(p_T/p_T(1))|
             \le C V_T\ell/L+\beta E_T/L .                          \tag{4}
$$
Using only the one-bond derivative on the seams between
the small boxes would lose a factor $\epsilon^{-2}$ there.

## 4. The open normalization

Each of the at most $C V_T/n$ boundary plaquettes with
both exterior and interior data costs between zero and
$2\beta$ in the action. Thus their omission in the ratio
of conditional integrals costs at most $\exp(C V_T\beta/n)$.
Under the pure open probability,
$$
             \log\mathbb E_{{\rm g},T}e^{\beta E_T/2}\le C V_T .
$$
For the numerator use open charts (2) dropping the
nonselected faces on the whole tile, and for the denominator
restrict the off-tree links to chords at most $1/\sqrt\beta$
in a tree gauge. The number of independent selected faces
is exactly the number of off-tree links. The two
$\beta^{-3/2}$ powers per such variable cancel in the
ratio. Rectangular lengths require no periodic identification.
Hölder gives $\log\mathbb E_{{\rm g},T}e^{2\beta E_T/L}
\le C V_T/L$. Jensen also gives
$\log\mathbb E_{{\rm g},T}e^{-\beta E_T/L}\ge-C V_T/L$.
Use (4) in both conditional integrals and Cauchy–Schwarz
in the numerator. Since $\beta/n+g^2\epsilon^{-2}\le C/L$,
this proves (1).

The comparison applies to events involving every time
slice of the tile simultaneously. Its error on $G^c$
uses the global volume range of the signed theorem.
For fermionic minors one must replace $|p|$ by the
restored majorant of signed §3, which has the same
exceptional integral by signed (5). In particular for
any fixed $A$ we have
$\delta_N e^{A\beta}\to0$ since $\log N\le C\beta$
and $\epsilon^{-176/9}=(\beta/4)^{44/27}$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
