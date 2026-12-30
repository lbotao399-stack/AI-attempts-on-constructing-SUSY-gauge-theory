# What the clipped rows have to pay

This is a deterministic comparison for **all** the raw
fields satisfying the following two local estimates. It
uses the true weak doubled row and a separate, linear
price for large plaquettes. It does not use the uncut
square of a large plaquette in that price.

## 1. The two inputs

Use November §§7.1, 7.3 and 10.1 with the fixed
fundamental metric and the [original stationary
ratios](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md).
Use native integer coordinates, take $R$ spacings
as one local length and write $t$ for the actual weak
threshold. Write $F_p=k(U_p)=(U_p-U_p^*)/2$,
$F^w_p=1_{\{r_p\le t\}}F_p$. The norm of $F_p$ in the
real Lie metric satisfies
$|F_p|^2=r_p^2(1-r_p^2/4)$. Put

$$
 W=(\sqrt{c_d}\,F^w,\ m\,\ell_U F),\qquad
 m_p=1_{\{r_q\le t\exp(d(p,q)/r_{\rm sel})\ \forall q\}}.
$$

Use the actual orientation of each whole channel and
the actual lifted paths for $\ell_U$. Combine the channels
as a direct sum with square roots of the averaging
weights. This gives the physical sum of squares. The
flat factor $J=(\sqrt{c_d}\,\mathrm{Id},\ell)^t$
satisfies $J(0)^*J(0)=\mathrm{Id}$ at zero momentum.
For several channels use the combined factor, with
the same identity. The path coefficients have summable
exponential row and column bounds in native units.

Assume on every cube of side $40R$ that

$$
 \frac12\sum |W|^2\le A_0<9\pi^2/5,\qquad
 t\sum_{r_p>t}r_p\le K .                               \tag{15}
$$

The width is a convenient allowance for buffers. First
hold the index data fixed and take $t\to0$,
$tR^2\to\infty$, with $K$ fixed. Constants below
can depend on the stage data. We explain their use
on an increasing schedule at the end.

For every $A_0<A<9\pi^2/5$, (15) implies
[(1)–(2) of the theorem](statement.md) for a
preliminary comparison field constructed below.
Here is why the sharp constant comes from the whole
doubled metric even if $c_d$ is small.

## 2. Estimating what was removed

The direct row gives $\|F^w\|_2\le \sqrt{2A_0/c_d}$
on each such cube. For $t\le1$ it also bounds the
$\ell^2$ norm of the weak chords by a fixed constant.
The large chords have local $\ell^1$ norm at most $K/t$.
Consequently the full chords have local $\ell^1$
norm bounded by $C R^2+K/t$.

Choose a fixed path cutoff $p_0$ and let $J_U^{[p_0]}$
be the covariantized factor keeping exactly its paths
of length at most $p_0$, including the direct row.
For any $\alpha>0$ take $p_0$ sufficiently large.
On cubes of side $20R$ write

$$
 W=J_U^{[p_0]} F^w+E+G,\qquad
 \|E\|_2\le\alpha,\qquad \|G\|_1\le C K/t .            \tag{16}
$$

Here the arrays are defined on the whole torus. These
estimates hold simultaneously on the indicated cubes.

* The unmasked tail acting on $F^w$ is $E$. Its local
  $\ell^2$ norm is bounded by the sum of absolute tail
  coefficients times the uniform local input bound.
  Each shifted input cube has the same size. Keep the
  complete labels, including winding paths.
* The retained part acting on $F-F^w$ contributes at
  most $C K/t$ to the local $\ell^1$ norm by the same
  argument with absolute coefficients. This holds
  even for a strong input reaching a retained row
  along a long path.
* The other term of $G$ is the deleted $\ell_U F^w$,
  up to sign. Each such row has size at most $Ct$.
  One strong face $q$ can be responsible for deletion
  at at most
  $C(1+r_{\rm sel}\log(r_q/t))^4\le C' r_q/t$
  anchors. This follows by counting the actual
  candidates in its channel and using
  $\sup_{z\ge1}(1+\log z)^4/z<\infty$.
  The candidate radius fits the buffer since
  $r_q\le2$ and $\log(1/t)=o(R)$. Summing over the
  true larger cube proves the claimed $\ell^1$ price.
  Bounded changes in orientation base points only
  enlarge the fixed constant.

This accounts for both the selector and the strong
inputs. Deleting only the direct strong rows in the
comparison would miss both effects.

## 3. Averages use only the zero momentum identity

For an integer $B$ let $P_B$ average over the native
box $[-B,B]^4$ with parallel transport back along
coordinate paths. Use the same paths on both sides of
a translated comparison wherever their endpoints agree.
Rebase the finitely many orientation channels at one
site by their endpoint transports, including orientation
signs. This is pointwise isometric. A fixed shift in
an anchor is included in the path labels below.
Let $D=J(0)^*$ on these components. It has norm one.
On any test cube $Q$ of side $10R$,

$$
 \|P_B D W\|_{2,Q}\le \|W\|_{2,Q^+}\le\sqrt{2A_0}
$$

by Jensen and translation counting. $Q^+$ contains
the complete averaging and reanchoring buffer.
The same averaging costs at most a fixed factor on
the $\ell^1$ errors, and no enlargement of the
$\ell^2$ error beyond the input buffer.

Call a site clean if every plaquette in the fixed
neighborhood needed by the truncated paths, the
averaging, all path comparisons and §4 below has
$r_p\le t$. For fixed $p_0,B$ and clean sites,

$$
 \left\|1_{\rm clean}
       (P_B D J_U^{[p_0]}F^w-P_B F^w)\right\|_{2,Q}
 \le C\big(\mathrm{tail}(p_0)+C_{p_0}/B+C_{p_0,B}t\big).
 \tag{17}
$$

Indeed for each truncated path of displacement $z$,
the concatenated average path and the prescribed
direct path to the same translated input differ by
a loop with chord at most $C_{p_0,B}t$ by sorting
axes. In the adjoint representation the norm error
is at most twice that. Bound its product with the
translated field in $\ell^2$ by the same constant
times the buffered norm. Replacing the translated
average box by the original one costs at most the
relative size of their symmetric difference,
$C|z|_1/(2B+1)$, times this norm. These bounds follow
by the triangle inequality for a sum of translated
arrays and remain valid with a restriction on the
output sites. The remaining constant matrix is
$D J^{[p_0]}(0)$, within the absolute omitted
coefficient sum of the identity. This proves (17).
Choose the cutoff first, then $B$, then take $t$
small. No positivity assumption on the Fourier
symbol away from zero beyond the given factorization
is needed for (17).

## 4. Making the comparison on links

Use the staple construction of
[packet 46](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source46_20261230/U10/Metric/u10-actual-stationary-metric-topological-action-via-gauge-covariant-smoothing-dec30.md)
with one change to make it defined on **every** raw
field. For a positive edge $e=(x,x+i)$ and $z$ in
the averaging box, form $Q_e^z$ by going from $x$
to $x+z$, following the translated edge, and returning
by the inverse translated path to $x+i$. Define

$$
 V_e=\exp\!\left(\operatorname{avg}_{z}
                         k(Q_e^z U_e^{-1})\right) U_e .
$$

Using the skew part in place of a logarithm keeps
the same first derivative at the identity. Everywhere,
by the ribbon estimate,

$$
 \|V_e-U_e\|\le C_B\sum_{p\text{ near }e}r_p,\qquad
 r_p(V)\le C_B\sum_{q\text{ near }p}r_q .
 \tag{18}
$$

Thus [(2) of the theorem](statement.md) costs at most
$C_B(R^{-1}+K/(tR^3))$.

On the clean sites the curvature comparison is

$$
 \|1_{\rm clean}(k(V_p)-(P_B F^w)_p)\|_{2,Q}
 \le C_B t .                                          \tag{19}
$$

In a local tree gauge all the links on that fixed
determining box differ from the identity by at most
$C_B t$ and by at most $C_B$ times the sum of the
plaquette chords there. The linearization of the
staple at flat links is the translated edge cochain
plus a gradient of the transverse path sum. Taking
the oriented curl kills the gradient. The transports
in $P_B$ multiply zero curvature at the base point.
The difference therefore has vanishing constant and
linear terms. Taylor's estimate supplies one factor
$C_B t$ and one local sum of chords. The buffered
weak $\ell^2$ bound and finite incidence give (19).
This proof is local and gauge covariant.

On clean sites the difference between $r_p(V)$ and
$|k(V_p)|$ costs a further $O_B(t^2)$ in $\ell^2$,
by (18) and the chord formula. Using (16)–(19), bound
$r_p(V)$ there by the sum of

1. the magnitude of the component of $P_B D W$ plus
   the absolute errors from (17), (19), chord conversion
   and $P_B D E$,
2. the magnitude of the component of $P_B D G$.

Use these as $a_p,b_p$ respectively. At other sites
put $a_p=0$, $b_p=r_p(V)$. The latter sites have a
strong witness within a fixed neighborhood. The
strong terms of (18) sum to at most $C_{p_0,B}K/t$.
The weak ones cost $O_{p_0,B}(t)$ per site, and the
number of these sites is at most $C_{p_0,B}K/t^2$.
Hence, with the errors in the first part chosen
smaller than $\sqrt{2A}-\sqrt{2A_0}$,

$$
 \|a\|_{2,Q}\le\sqrt{2A},\qquad
 R^{-2}\|b\|_{1,Q}\le C_{p_0,B} K/(tR^2)=o(1).
$$

This proves the comparison. Even a completely
nonadmissible cluster is allowed in the second
part if its **true** summed bound holds. The connection
used to price the first part has not replaced the
field in a physical weight.

## 5. Uniformity

For fixed data all error coefficients above are finite
before $t$ and $R$ are chosen. At changing indices choose
$p_0,B$ and the finite path and Taylor constants at
each index before its delay. The hypotheses are that
all the stated buffers fit, that the two errors in
(17), (19) involving $t$ meet the chosen strict slack
together with the chord error, and that the right sides
in (2) and the last $\ell^1$ estimate tend uniformly
to zero. In particular one must retain $K$, the metric
floor $c_d$, the path constants and the selector
multiplicity in these tests. [Application](application.md)
gives an explicit sufficient set of scale margins.
