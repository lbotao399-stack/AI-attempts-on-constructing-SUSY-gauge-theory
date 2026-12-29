# Recovery of the projected tensor, including one arbitrary discrepancy

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6, author, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/401ff31e12cc2f579e0b2ba52b2d1dea205c90a4).
[Projected moment criterion](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-arbitrary-sharp-composite-residual-projected-moment-criterion-dec29.md)
from [PR 1502](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1502).
The new results below are conditional on the indicated spatial
inequalities. No grade change.

## 1. The assertion

Use the setting, two spatial tests, two windows and notation of
[Blocks §1](blocks.md). On each draw define
$\mathcal T_{p,r}(I)$ to be the Hilbert norm of the full complex
coefficient tensor
$$
    W\left(I;\sqrt q\,x_1^\dagger E_+,\ldots,\sqrt q\,x_p^\dagger E_+,
              \sqrt q\,y_1^\dagger E_-,\ldots,\sqrt q\,y_r^\dagger E_-\right)
$$
in the ordinary variables, each summed over an independent
orthonormal basis. $I$, when present, is one unscaled, uncut
$f$ of plus sign. Also define $\mathcal U_{p,r}(f)$ for
$r\ge1$ by replacing **only the last** $E_-$ by $1-E_-$.
For $p+r\le m_0$ write
$$
     M(I)=\sum_{i+j\le m_0}\Psi_{i,j}(I).
$$
The following estimates hold pointwise on $\mathcal A$ with
a positive constant $C$ bounded by a fixed polynomial in
$1+h^{-1}+\nu^{-1}+G$ at fixed $d,m_0$.
$$
 \boxed{\quad \mathcal T_{p,r}(I)\le C M(I),\qquad
            \mathcal U_{p,r}(f)\le C M(f).\quad}                    \tag{1}
$$
The constant does not involve either rank or the smallest
positive height. Only one high ordinary argument is allowed
in $\mathcal U$, and its sign is opposite the mark. This is
enough for [all sharp residuals](sharp.md). A complete
unprojected high trace need not satisfy (1).

## 2. A single exceptional direction

Use the star coefficient $W^\star$ of
[Compression §§1–2](../mass_gap_d01_spatial_low_trace_transfer_20261229/compression.md),
with no output and cutoff $b$. It keeps the entire kernel
top, the original complementary coefficient and every
incidence of the one mark. Ordinary mixed incidences use
only $Z_0$. This definition makes sense on every singular
stratum. For fixed ordinary plus variables the tensor in
the $r$ ordinary minus variables lies in
$$
     V^{\otimes r}+\sum_{j=1}^r
             V^{\otimes(j-1)}\otimes\mathbb C g\otimes V^{\otimes(r-j)},
     \qquad V=\operatorname{ran}P_- .                                \tag{2}
$$
Indeed the minus kernel columns and all ordinary pair
columns are in $V$. The only extra column is the transpose
of the full mixed row from $f$, and it can occur just once.
Take $g=0$ when the mark is absent. All these spaces are
fixed on the draw, independent of the ordinary plus arguments.

Here is the needed spatial fact. There is a set $B_0$, empty
or a union of at most $m_0+2$ balls of radius $2h$, chosen
using $V,g$ alone. Fix at most $p$ cells of diameter at most
$h/8$ at distance at least $3h$ from $B_0$. For any tensor
$T$ in (2), let $R_s$ denote its norm on minus tuples
mutually at distance at least $h$, also at distance at least
$h$ from **each entire cell**. Then
$$
                       \|T\|\le C R_s.                              \tag{3}
$$

We use the following elementary slicing rule. If each
coordinate slice of a tensor belongs to a subspace that
retains a fraction $\lambda$ in norm on the allowed set for
that coordinate, with the allowed set depending only on
earlier coordinates, the final restricted norm is at least
$\lambda^r$ times the original norm. Sum the squared
inequality in the last coordinate with the earlier restrictions
in force, then remove one restriction at a time backwards.
The free sums in later coordinates remain inside the
estimate. See [Slices.lean](Slices.lean).

Set $\epsilon=\nu^{2m_0}/(16(m_0+1))$. If all unit vectors
of $V+\mathbb C g$ retain norm at least $\epsilon$ outside
every union of at most $m_0+2$ balls of radius $2h$, use
$B_0=\varnothing$. For each new minus argument delete
such balls about one representative of each given cell and
each earlier minus site. The rule gives
$R_s\ge\epsilon^r\|T\|$. This always works without a mark.

Otherwise choose a unit $l\in V+\mathbb C g$ with norm
less than $\epsilon$ off such a union $B_0$. Then $l\notin V$,
so we can use it in place of $g$ in (2). Expand
$$
        T=T_0+\sum_{j=1}^r l_j T_j .
$$
Here $l_j$ inserts $l$ in place $j$ and $T_0,T_j$ have all
their coordinates in $V$. No bound on this change of
coordinates is assumed. Put $A=\|T_0\|$, $B=\sum_j\|T_j\|$,
$u_0=\nu^r$.

* First take every minus coordinate outside the balls
  of $B_0$ enlarged to radius $4h$, also deleting the
  earlier sites and given cells as above. By slicing
  on $V$, $u_0 A\le R_s+\epsilon B$.
* Next take the $j$th coordinate **inside** $B_0$ and
  all others outside those enlarged balls, with the same
  separations on the others. These are admissible tuples.
  The inside coordinate has distance at least $2h$ from
  the other minus coordinates. Its $l$ norm is at least
  $1/2$. For $r\ge1$ this gives
  $(u_0/2)\|T_j\|\le R_s+A+\epsilon B$.

There are at most $m_0+2+p+r$ balls in these uses of
the spatial test. Summing the second bound and using the
first gives $u_0^2 B\le4r(R_s+\epsilon B)$. Since
$8r\epsilon\le u_0^2$, one obtains
$$
                 u_0^2\|T\|\le (2+8r)R_s .
$$
For $r=0$ there is no loss. This proves (3), including the
case of a highly concentrated extra direction. Neither an
escape estimate on that direction nor a bound on its norm
has entered the proof. See [Exception.lean](Exception.lean).

## 3. Local tests on the plus variables

Partition the torus into $J_1\le C_d h^{-4}$ disjoint
half-open cells of diameter at most $h/8$, for instance
by dividing each axis into $\lceil16d/h\rceil$ equal parts.
For each cell $C$ choose an orthonormal basis of
$$
                 U'_C=\operatorname{ran}(\mathbf1_C E_+).
$$
Its size is at most $R+k$. The bases of distinct cells are
mutually orthogonal. Use ordered cell lists with each cell
at distance at least $3h$ from $B_0$ and from the other
cells. Only this step uses the optional set $B_0$.

For $v\in\operatorname{ran}E_+$, after fewer than $p$ cells
have been chosen, the sum of squared coefficients on all
allowed next bases is at least $\nu^2\|v\|^2$. Indeed, in
any one cell $\Pi_{U'_C}v=\mathbf1_C v$. The rejected cells
are contained in balls about the centers used for $B_0$ and
about representatives of the preceding cells, with radii
at most $8h$. The spatial test applies. Thus on tensors
supported in $E_+$ on every plus coordinate, this list of
tests recovers at least $\nu^p$ of the norm by slicing.
One can equally slice in the physical site basis and then
change to the local bases on each retained product of cells.
This reasoning is valid with arbitrary extra Hilbert indices.

Let $N_{p,r}(I)$ be the norm of $W^\star$ on these plus
test lists and the **entire** minus coordinate list.
Let $N^s_{p,r}$ impose also the minus restrictions in (3).
By (2)–(3), $N_{p,r}\le C N^s_{p,r}$. In particular this
step precedes any projection of the minus arguments.

## 4. Paying for omitted incidences

In the ordinary slot variables the star reading is the
original coefficient polynomial multiplied by the exterior
exponential of the **negative** omitted ordinary form
$Z_H$. This follows by multiplication of even exponentials
against the compulsory kernel top, as in
[Compression §4](../mass_gap_d01_spatial_low_trace_transfer_20261229/compression.md).
There is no omitted incidence on $f$.

Put $B_1=G\sqrt{J_1(R+k)}$. The Hilbert norm of any one
omitted pair on all the plus test rows and all ordinary
minus coordinates is at most $H\sqrt{J_1(R+k)}\le B_1$.
Expand $N^s$ by the triangle inequality over partial
matchings. In a term with $j$ omitted pairs drop every
restriction involving those $2j$ variables. The variables
on the omitted edges then sum independently. Keep the
separation conditions among the remaining variables.
On the remaining word use Bessel in each remaining cell
and then sum over the disjoint cell lists. The minus
restrictions were relative to **entire cells**, so the
remaining physical tuples are all separated. This gives
$$
 N_{p,r}(I)\le C\sum_{j=0}^{\min(p,r)}
                         B_1^j\Psi_{p-j,r-j}(I) .                   \tag{4}
$$
The number of matchings is bounded in terms of $m_0$.
In particular the remaining coefficient in this argument
is the original one. There is no estimate for an absolute
selection of its internal Wick summands.

Below [Blocks (2)](blocks.md), $B_1\le C$. Above or at that
threshold $k\le R$ and
$$
 B_1\le 128\sqrt{J_1}\nu^{-4}\cdot\frac{\nu^4D\sqrt R}{32}.
$$
Apply [Blocks (3)](blocks.md) $j$ times to the corresponding
term of (4). More generally for $e=0,1$ and $p+r+2e\le m_0$,
$$
                  B_1^e N_{p,r}(I)\le C M(I).                      \tag{5}
$$
For $e=1$ use one more application, ending at $(p+1,r+1)$.
The kernel and mark stay fixed, even though the number of
ordinary coordinates changes. The case $B_1=0$ needs no
division. See [Extension.lean](Extension.lean) and
[Transfer.lean](Transfer.lean).

## 5. Recover the target and the high incidence

Project all minus coordinates in $N_{p,r}$ to $E_-$.
This is contractive. Each ordinary plus slot must now
also be in the target, by the kernel top and the
equal-height mixed blocks. On the resulting coefficient
the star prescription agrees with the original one.
The plus sampling bound of §3 gives
$$
       \nu^p\mathcal T_{p,r}(I)\le N_{p,r}(I).
$$
This also proves $B_1\mathcal T_{p,r}(I)\le C M(I)$
whenever $p+r+2\le m_0$.

For the second assertion project just the first $r-1$
minus coordinates to $E_-$ and the last to $1-E_-$.
Expand at this last coordinate.

* If the partner is $f$, all remaining plus coordinates
  are forced to $E_+$. The star rule keeps this entire
  incidence. This summand is exactly the sought original
  tensor defining $\mathcal U$ sampled on the plus cells.
  Indeed with the plus coordinates projected, the high
  minus coordinate can only pair with $f$.
* If the partner is an ordinary plus argument, the block
  is restricted to $[t,b)$ and its norm on the plus tests
  and high minus coordinates is at most $B_1$. The smaller
  word still contains $f$ and all its remaining ordinary
  coordinates are forced to the target. Dropping the list
  restrictions on the removed plus argument and using
  Bessel on the others bounds each such summand by
  $B_1\mathcal T_{p-1,r-1}(f)$.

Thus for $r\ge1$
$$
 \nu^p\mathcal U_{p,r}(f)
    \le N_{p,r}(f)+p B_1\mathcal T_{p-1,r-1}(f) ,
$$
omitting the second term if $p=0$. Equation (5) gives
(1). In particular the high incidence of the mark is
estimated in the same undivided word. Bounding its
inverse alone would lose the marked gain.

All intermediate bases and exceptional sets were used
only to prove deterministic inequalities with uniform
constants. The resulting spectral norms are Borel functions
of the given matrices and measurable cuts, as are the
physical sums. No measurable choice of maximizing frames
or of an exceptional vector is required.
