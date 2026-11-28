# Complete source norms and an original collective Wilson improvement

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/global_source_control`. 27 November 2026, America/Los_Angeles.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.
Immutable input: `7975559cfced4d02dced8ed40a9e011bf7b3771c`.

The full-block second-derivative estimate and the use of a true joint
minimum in section 3 were contributed by `/root`. The source determinant
identity, its full-column comparison, the radius choice in section 3,
and the collective field calculation were developed by the author.
Separate internal AI review must cover both contributions.

This proves an exact complete-source identity, joint-block conditional
tails, and a definite collective improvement of the original rough flux
field that minimized every single-link conditional action. It does not
prove actual Ward endpoint ratios, the required scaled-mass limit, or a
tuned mass. The original signed partition is retained throughout as the
physical normalization; the positive laws below are explicitly auxiliary
absolute or norm laws.

## 1. Every raw source coefficient at its specified weight

Keep the complete original Wilson matrix [1, equation (2)],

\[
D_W(m)=m+4-\frac12\sum_{\mu=0}^{3}
\bigl[(1-\gamma_\mu)T_\mu+(1+\gamma_\mu)T_\mu^\dagger\bigr].
\tag{1}
\]

The physical space has all `12N^4` site-spin-color coordinates. Every
temporal seam sign is in the original shifts. The original charge matrix
is unitary, `CD_W` is skew, and the oriented measure is
`d lambda/Pf C`. Thus `|Pf C|=1`. No restricted spinor operator is used.

For this section only, take the entire original raw-coordinate source
family, with one row for every original coordinate. Retain the existing
source-weight convention [2, equation (1)],

\[
\|P_m(U)\|_t^2
=\sum_{I\subset\{1,\ldots,12N^4\}}t^{|I|}|P_{m,I}(U)|^2,
\qquad t\ge0.
\tag{2}
\]

Here `t` is that source weight, not a time separation. Every output subset
is present. The odd coefficients are zero by the complete Gaussian
parity; their source tags are not removed. If an exterior norm is instead
written with weights `h_eta^(2|I|)`, its weight in (2) is exactly
`t=h_eta^2`.

For a subset `I={i_1<...<i_(2k)}`, the original coefficient formula [3,
equation (5)] specializes to

\[
P_{m,I}(U)=
\frac{(-1)^{\sum_{a=1}^{2k}(i_a-a)}}{\operatorname{Pf}C}
\operatorname{Pf}\bigl((CD_W(m;U))_{I^c}\bigr).
\tag{3}
\]

The complement retains its original order. This is a polynomial identity
through every kernel. In particular it does not divide by the vacuum
Pfaffian.

Expand the following full doubled Pfaffian by its cross-block pairs:

\[
\begin{aligned}
&\operatorname{Pf}
\begin{pmatrix}
CD_W&tI\\-tI&(CD_W)^\dagger
\end{pmatrix}\\
&\quad=
(-1)^{(12N^4)(12N^4-1)/2}
\sum_{\substack{J\subset\{1,\ldots,12N^4\}\\ |J|\ {
\rm even}}}
t^{12N^4-|J|}\left|\operatorname{Pf}((CD_W)_J)\right|^2\\
&\quad=\|P_m(U)\|_t^2.
\end{aligned}
\tag{4}
\]

To check the signs, a nonzero cross-block matching pairs exactly the
same complementary coordinates because its matrix is `tI`. The two
remaining principal Pfaffians have the same coordinate set `J`.
Conjugate transposition contributes `(-1)^(|J|/2)` to their product;
the cross-pair reordering contributes the compensating parity, leaving
the common sign displayed in (4). This common sign is one because
`12N^4` is divisible by four. Equations (2) and (3) give the last equality.
Every complementary Pfaffian and its original sign have been accounted
for before taking the squared norm.

Squaring (4), the block determinant identity gives

\[
\begin{aligned}
\|P_m(U)\|_t^4
&=\det\begin{pmatrix}CD_W&tI\\-tI&(CD_W)^\dagger\end{pmatrix}\\
&=\det\bigl((CD_W)^\dagger CD_W+t^2I\bigr)\\
&=\det\bigl(D_W^\dagger D_W+t^2I\bigr).
\end{aligned}
\tag{5}
\]

The determinant identity follows first when the diagonal skew block is
invertible by the full Schur formula, and then for every block by
polynomial continuation. Its use does not discard any physical
coordinates. Since (2) is nonnegative,

\[
\boxed{
\|P_m(U)\|_t^2=\det(D_W^\dagger D_W+t^2I)^{1/2},
\qquad
\|P_m(U)\|_t=\det(D_W^\dagger D_W+t^2I)^{1/4}.
}
\tag{6}
\]

This includes zero mass, the negative endpoint `m=-1/2592`, and all
physical kernels. For `t>0` the complete norm is strictly positive. At
`t=0` equation (6) remains true, but it is the absolute vacuum Pfaffian
and may vanish.

Equation (6) concerns the entire raw-coordinate source family. A unitary
change of the entire source basis, including the original unitary charge
congruence, preserves (2): its induced transformation on each full
exterior degree is unitary and `t` is constant within that degree. A
general clover-dressed or nonuniformly weighted family does not satisfy
(6) without its actual source matrix. Such families remain covered by
the polynomial estimates in section 3.

## 2. Full-column comparison through a physical kernel

For `N>=3`, changing one original link changes both complete Wilson hop blocks.
The original rank calculation [4, equations (15)–(16)] gives

\[
\operatorname{rank}(D_W(m;U)-D_W(m;V))\le8,
\qquad \|D_W(m;U)-D_W(m;V)\|\le2.
\tag{7}
\]

For completeness, the difference of two adjoint rotations has color
rank at most two and norm at most two. Each factor
`(1-gamma_mu)/2` or `(1+gamma_mu)/2` has spinor rank two and norm one.
The two opposite hops occupy the two opposite endpoint blocks, so their
full combined rank is at most eight and their combined norm is at most
two. Their original thermal signs have modulus one. This argument
retains all four spinor coordinates and all three colors at both ends.

Consider all columns of the full rectangular matrix

\[
\begin{pmatrix}D_W(m;V)\\tI\end{pmatrix},\qquad t>0.
\tag{8}
\]

Its Gram matrix is `D_W(m;V)^dagger D_W(m;V)+t^2 I`, with smallest
eigenvalue at least `t^2`. Multiply both full column matrices for `U`
and `V` on the right by the inverse positive square root of this same
Gram matrix. The `V` columns are then orthonormal. The difference of
the two full column matrices has rank at most eight and norm at most
`2/t`.

Choose a complete orthonormal column basis beginning with the kernel of
that difference. All its unchanged columns are still orthonormal; every
remaining column has norm at most `1+2/t`. Hadamard's Gram inequality on
**all** columns bounds the full column-volume ratio by `(1+2/t)^8`.
The source norm in (6) is the square root of this column volume. Swap
`U` and `V` for the reverse inequality. Therefore

\[
\boxed{
(1+2/t)^{-4}\le
\frac{\|P_m(U)\|_t}{\|P_m(V)\|_t}
\le(1+2/t)^4.
}
\tag{9}
\]

The choice of a full orthonormal basis is only a determinant proof;
every physical coordinate remains in (8). There is no physical
subspace restriction. Replacing `B` links sequentially gives exponent
`4B`. At `t=1` the one-link factor is exactly `81`. At the prescribed
weight `t=h_eta^2` it is `(1+2/h_eta^2)^4`; a shrinking physical source
radius cannot be silently replaced by one. No finite ratio is asserted
at `t=0`.

## 3. A joint-block tail with all exterior links retained

Fix any `B` original links and all other original links. The block
minimum below is the true joint minimum of the complete original action

\[
S_W=2\sum_p(2-\operatorname{tr}_{\mathbf2}U_p).
\tag{10}
\]

It exists by compactness. Choose one minimizer; no uniqueness or
coordinate-descent claim is needed. Center a separate stereographic cube
at each selected minimizing link, using the unchanged normalized Haar
chart [4, equation (3)]. Each chart coordinate lies in `[-r,r]^3`, where

\[
r=\min\{1,g/24\}.
\tag{11}
\]

The geodesic from a minimizing link to its chart value has Hermitian
generator of norm `2 arctan |z|`, bounded by `2 sqrt(3) r`. Along the
simultaneous geodesics, the absolute second derivative of a single
plaquette action is at most four times the square of the sum of its
selected generator norms. There are at most four such links in that
plaquette; every selected link is incident to six plaquettes. Thus

\[
\begin{aligned}
|S_W''|&\le96\sum_{\text{selected links}}\|H_e\|^2,\\
S_W(U)-\min_{\text{selected links}}S_W
&\le48\sum_{\text{selected links}}\|H_e\|^2\\
&\le576Br^2\le Bg^2.
\end{aligned}
\tag{12}
\]

Here `H_e` is the generator of that link's full geodesic; it is not a
new field in the model. The first derivative vanishes at the true joint
minimum. The factor one half in the integrated second derivative gives
48. Fundamental trace modulus is at most twice operator norm, explaining
the initial plaquette factor four. Exterior links and plaquettes remain
in every derivative. The calculation holds for `N>=3`.

Each cube has normalized Haar measure at least

\[
\frac4{\pi^2}\,4^{-3}(2r)^3
=\frac{r^3}{2\pi^2}.
\tag{13}
\]

Under the auxiliary law with full density
`exp(-S_W/g^2) ||P_m(U)||_t`, condition on the exterior. Bound its tail
numerator by the supremum of the complete source norm times
`exp[-(min S_W+s)/g^2]`. Equations (9), (12), and (13) bound the
denominator from below by that same supremum times
`(1+2/t)^(-4B) (r^3/(2 pi^2))^B exp[-min S_W/g^2-B]`.
Consequently, for `t>0` and `s>=0`,

\[
\boxed{
\begin{aligned}
&\Pr_{\|P_m\|_t}\!\left(
S_W-\min_{\text{selected links}}S_W\ge s
\ \middle|\ \text{all exterior links}\right)\\
&\quad\le\min\left\{1,
\left[2e\pi^2(1+2/t)^4\max\{1,24/g\}^{3}\right]^B
e^{-s/g^2}\right\}.
\end{aligned}}
\tag{14}
\]

This is independent of the mass and has no inverse physical Dirac
operator. It is not a probability under the original signed integrand.

There is a second bound without any source-radius price. A complete
polynomial source vector has quaternion degree at most four in each
separate link for raw coordinates, and at most six for the complete
two-current coefficient tensor [4, section 1]. The imported clover-source
degree statements retain their hypothesis `N>=6`. The full single-link
Legendre inequalities [4, equations (7)–(9)] tensorize. To justify this
without an output-dimension factor, apply the vector-valued inequality
to the first variable group with all others fixed, integrate over the
remaining cubes, and use `integral sup >= sup integral`. Repeat for
every group. This retains every source coordinate and every mixed
coefficient. Any fixed norm or fixed source weights may be applied
before this procedure, including weights depending on `N` that are held
fixed while integrating at that `N`.

With `p` the complete vector or a specified original coefficient, the
degree-four result is

\[
\boxed{
\begin{aligned}
&\Pr_{\|p\|}\!\left(
S_W-\min_{\text{selected links}}S_W\ge s
\ \middle|\ \text{all exterior links}\right)\\
&\quad\le\min\left\{1,
\left[21969377792e\pi^2\max\{1,24/g\}^{11}\right]^B
e^{-s/g^2}\right\}.
\end{aligned}}
\tag{15}
\]

For the complete two-current tensor, including all four spinor outputs,
the exact replacement is

\[
\boxed{
\left[170285328588800e\pi^2\max\{1,24/g\}^{15}\right]^B
e^{-s/g^2}.
}
\tag{16}
\]

For every `2k`-current coefficient replace the integer in (15) by

\[
\frac{4^{7+2k}}{32}
\sum_{i+j+\ell\le8+4k}
(2i+1)(2j+1)(2\ell+1)3^{i+j+\ell},
\tag{17}
\]

and replace eleven by `11+4k`. For the complete family of `q` original
four-spinor currents, including every output subset, use `k=2q`.
Additional gauge-dependent source contacts require their actual
polynomial degree. Formula (16) is not asserted for arbitrary additional
contacts or for the cubic Ward defect.

Every auxiliary coefficient or norm probability here is used only when
its full positive normalizer is nonzero. An identically zero coefficient,
including an odd coefficient, contributes a trivial zero integral and
defines no normalized law. The full raw norm with `t>0` is everywhere
positive and has no such exception.

For an individual coefficient, exteriors with zero conditional
normalizer have zero marginal measure under its absolute law. No
division is made there. For the full raw norm with `t>0`, the normalizer
is positive on every exterior. At a fixed original source weight one
may take the smaller of (14) and (15). Both bounds keep all independent
gauge integrations: one application conditions a specified original
history, and repeated applications to separate histories retain their
separate integrations.

## 4. An explicit 343-link improvement of the actual rough flux field

Take `6|N`, `N>=12`, and the original periodic gauge field [4, section 6]

\[
U_0(x)=\exp(i\pi x_1\sigma_3/3),
\qquad U_1(x)=U_2(x)=U_3(x)=I.
\tag{18}
\]

Every single-link conditional excess is zero, while its `01` plaquettes
are `exp(-i pi sigma_3/3)` and its full original action is `2N^4`.
Keep all links except the temporal links based at
`x_0=0`, `0<=x_1,x_2,x_3<=6`. Replace precisely those `7^3=343`
links by

\[
\boxed{U_0'(x)=\frac45 U_0(x)+\frac{3i}{5}\sigma_1.}
\tag{19}
\]

Their quaternion coefficients have squared sum `16/25+9/25=1`, so
each replacement lies in the original `SU(2)` group. This is a finite
non-Abelian change, not a discarded-field approximation. Fermions retain
their original thermal seam even if the selected time slice is translated
to that seam.

Only plaquettes in the three temporal-spatial planes change. The exact
fundamental trace calculations and complete counts are

| Affected plaquettes | Count | Original trace | New trace | Action change per plaquette |
|---|---:|---:|---:|---:|
| Internal `01` | `6*7^2=294` | `1` | `34/25` | `-18/25` |
| Internal `02` and `03` | `2*6*7^2=588` | `2` | `2` | `0` |
| Boundary `01` | `2*7^2=98` | `1` | `4/5` | `2/5` |
| Boundary `02` and `03` | `4*7^2=196` | `2` | `8/5` | `4/5` |

There are `1176` affected plaquettes. In an internal `01` plaquette,
the scalar quaternion product is `(16/25)(1/2)+9/25=17/25`.
At a boundary the perpendicular quaternion product has zero scalar
part, leaving the factor `4/5` times the original trace. These are all
plaquettes affected by (19). Thus

\[
\boxed{
S_W(U')-S_W(U)
=294\left(-\frac{18}{25}\right)
+98\left(\frac25\right)
+196\left(\frac45\right)
=-\frac{392}{25}.
}
\tag{20}
\]

For comparison, the same calculation for a spatial cube of side `L`
and coefficients `cos alpha`, `sin alpha` gives exactly

\[
2L^2(1-\cos\alpha)
\left[10-(L-1)(1+\cos\alpha)\right].
\tag{21}
\]

Here `L` is an integer with `1<=L<=N-2`, counting the vertices per spatial
side in this finite update, and `alpha` is only its mixing angle. Equation (20)
uses `L=7`, `cos alpha=4/5`; no limiting expansion is used.

All four clover leaves still define the current [1, equation (4)]. For
example, at `x=(0,3,3,3)` their complete sum after (19) is

\[
\boxed{
F_{01}(0,3,3,3)
=\frac{3i\sqrt3}{25}\sigma_2
-\frac{41i\sqrt3}{100}\sigma_3.
}
\tag{22}
\]

Two leaves pass through the changed temporal slice and two through the
unchanged preceding slice. Boundary clovers also remain; none are set
to zero by (22). The checker multiplies all four original leaf paths at
the center and at specified boundary and seam points. The action gain
uses the entire affected plaquette set and does not infer a physical
current ratio from this one displayed curvature.

## 5. A positive-measure family with a uniform collective gain

Consider the `2989` distinct original links in the affected plaquettes
of section 4. Require each to have operator-norm distance strictly less
than `1/3750` from its corresponding flux link (18). This specifies a nonempty open family of
positive product Haar measure. It includes all exterior links incident
to those plaquettes; every other exterior link is arbitrary.

For an arbitrary field in this family, replace its selected 343 links
by the **fixed** target values (19), retaining its own exterior. Do not
apply the affine formula (19) to a general link: that formula only
defines the fixed target from (18).

For any plaquette, telescoping its four unitary factors gives

\[
|S_p(U)-S_p(V)|\le
4\sum_{e\in p}\|U_e-V_e\|.
\tag{23}
\]

There are `4*1176=4704` link incidences in the original affected
plaquettes. After replacement, only exterior-link errors remain:
the two spatial edges of each such plaquette give `2352` incidences,
and boundary temporal edges give `294`, for a total of `2646`.
Consequently the error in the action difference (20) is at most

\[
\frac{4(4704+2646)}{3750}
=\frac{29400}{3750}
=\frac{196}{25}.
\tag{24}
\]

Every field in this family therefore has a 343-link joint action excess
of at least

\[
\boxed{\frac{392}{25}-\frac{196}{25}=\frac{196}{25}.}
\tag{25}
\]

The distinct-link count is exact: `343+6*49=637` temporal links,
and `2*3*8*49=2352` spatial links, totaling `2989`. Periodic translates
give the same result, including a cube crossing a spatial seam. Gauge
transforms of any such family have the same action-excess property;
no integration over a gauge-fixed space is used. More precisely, a gauge
transformation maps the selected-link minimization bijectively onto the
minimization with the transformed fixed exterior. The joint action excess
is therefore gauge invariant. The entire gauge saturation of this family
is contained in the very same excess event (25), without a union over
gauge transformations and without assuming the source coefficient law
is gauge invariant. This observation was contributed by `/root`.

On the original running curve `g_N^2=K_0/log N`, a union bound over
`N^4` translates of this specified local family, or of its entire gauge
saturation, and (15) give

\[
\boxed{
\begin{aligned}
&\Pr_{\|p\|}(\text{at least one such translated near-flux family})\\
&\quad\le\min\left\{1,
N^{4-196/(25K_0)}
\left[21969377792e\pi^2
\max\left\{1,24\sqrt{\frac{\log N}{K_0}}\right\}^{11}
\right]^{343}\right\}.
\end{aligned}}
\tag{26}
\]

For a complete two-current norm use the constant and power in (16);
for every other fixed finite original source family use its complete
degree from (17). The bound tends to zero whenever

\[
\boxed{0<K_0<\frac{49}{25}.}
\tag{27}
\]

Indeed the power of `N` is then strictly negative and all remaining
`N` dependence is a fixed power of `log N`. This statement holds for
every real mass, including `-1/2592`, and for prescribed source weights
depending on `N` in the polynomial bound. No independence of overlapping
translated families is assumed. At a fixed positive source weight the
raw norm may instead use (14); at `t=1` its bracket is
`162 e pi^2 max(1,24/g_N)^3`.

## 6. Exact boundary of this result

The previous field had zero one-link excess and nonzero plaquette
curvature. Equations (19)–(25) supply an actual finite collective
improvement and a nonempty open neighborhood with a uniform improvement.
Equation (26) is a complete original-source weighted suppression of
that specified family.

The calculation does not prove that every rough field belongs to such
a family, or that every rough field has a block improvement bounded
below uniformly in `N`. It does not bound an arbitrary rough complement.
It also supplies no lower bound on the individual physical current
signal against which an absolute bad-set integral would have to be
compared. A tail tending to zero under a positive source norm can remain
larger than a physical current amplitude that decreases exponentially
with separation; the stated bounds do not resolve that comparison.

In particular neither the positive complete-source normalization nor an
absolute-minor normalization is substituted for
`Z_N(m,beta,0)`. The signed physical normalization, every source contact,
all four spinor outputs, all clover leaves, and all independent histories
remain part of the unresolved original Ward quotients. No mass-gap
assumption enters. No full `N=36` physical integral is evaluated.
B08.3 and its actual scaled-mass limit remain open, and no score change
is requested.

## 7. Verification and pinned sources

The companion checker declares eight grouped exact finite checks. Its count
does not count inner coordinate subsets, sites, source weights, or
translated cases as separate checks. The 12-coordinate Pfaffian fixture
tests the complete four-spinor/three-color algebra; it is not represented
as a full physical lattice integral. The universal conclusions rely on
the analytic proofs above.

Replay the frozen certificate without rewriting it:

```text
python3 running_mass40p45/global_source_control/verify_complete_source_block_improvement.py
```

The eight groups cover the complete complementary coefficients and
charge congruence; weighted doubled Pfaffian and Gram identities through
kernels; the complete hopping update and norm comparison; joint-block
constants and complete Legendre sums; every affected plaquette of the
collective field; the robust neighborhood geometry; all four clover
leaves and all four current spinor outputs; and the exact running-curve
exponents. Source hash checks are additional input validation, not
additional scientific groups.

The source registry records the exact Git blob, byte count and SHA-256
for every pinned input copied below. The root publication must record
the separately attributed internal AI review and its actual outcome.

[1]: sources/current_and_ward.md
[2]: sources/volume_uniform_current_sources.md
[3]: sources/direct_negative_source_domain.md
[4]: sources/conditional_energy_tails.md
