# The entire source series up to the equal-child spin kernel

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1, C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Keep [the common mass and tests (1)–(4)](overlap_thermal_probe_rows_dec24.md)
through **c084813782603c55d1fa339f0e27846cc5bc2755**.
In particular $a/\sqrt{\ell}\le m\le a$ with $\ell=1+\log\beta$.
Use the original thermal integral throughout.

## 1. Actual and comparison coefficients

Use any finite lists of equation and ordinary tags in this
order, with the physical insertions
$a^{-1/2}v_i^T D_m\lambda$ and $a^{1/2}v_j^T\lambda$.
Thus their site powers are $a^{3/2}$ and $a^{5/2}$.
The original equation subtraction, source order and skew
exponent are those of [series §1](overlap_thermal_rows_series_dec23.md),
blob **3c1964e0d8b837825adc51bc7390bbe08e24f34f**.
At each field use the conditional polynomial $H$ with
vacuum coefficient one. Its three upper blocks are
$$
                    0,\qquad M_{ij}=v_i^T C^{-1}v_j,
                         \qquad (a/m)N_{ij}.                       \tag{1}
$$
There is no subtraction on ordinary pairs. Formula (1)
follows from the undivided square completion before dividing
by the positive $p_m$. In particular the full inverse is
taken also on the kernel of $D$.

Take any fixed graph of straight axis products on the common
refining grids, with consistent lifts and spin signs where
needed. Include all connectors in [frames §1](overlap_thermal_rows_frames_dec23.md),
blob **80bd540f3ca0778c4443105c2982e1c28be27f10**,
and all tree transports $g_{i,X}$ of rows §2. Use one
common refinement into disjoint straight edges, splitting
at every endpoint and intersection. If necessary refine the
fixed physical parent width $ab$ first so that all graph
vertices lie on that grid. This introduces finitely many
additional parents, with no change to the proof of rows (4).
One can keep $ab$ at any such fixed refinement. Each straight
edge is a product of width-$b$ links. Use the resulting
finite array $W$ of width-$b$ fundamental products as the
observation variable, retaining repetitions, inverses and
subdivision by composition. Write $dg$ for product Haar
probability on that array.

For each mixed pair use the [connector table](overlap_thermal_rows_frames_dec23.md)
on every parent $X$, with its original orientation
$G_{ij}(W;X)$ from the second frame to the first.
A zero entry means the zero matrix. Use the discrete sum
$$
 M^*_{ij}(W)=a^4
     \sum_{\substack{X\\\text{parents}}}
     \sum_{\substack{x\in X\\\text{sites}}}
            f_i(ax)^T G_{ij}(W;X) C^{-1} f_j(ax).
$$
This uses the profile values exactly for arbitrary arrays.
For two tree tags $G_{ij}=g_{i,X}g_{j,X}^T$,
including different resolutions. For two four-run tags
the connector survives only for equal $y,z,t$ corner
coordinates. For two six-run tags it survives only for
equal $z,x,t$ corner coordinates. These are respectively
the straight connectors in $x$ and $y$. Different types
have zero mixed comparison.

For $W$ or for replacement values $g$ define $H^0(W;U)$
by the three upper blocks
$$
                 0,\qquad M^*_{ij}(W),\qquad
                              (a/m)N^0_{ij}(W;U).                   \tag{2}
$$
Here $N^0$ is exactly rows (3), with its external connectors
evaluated on the indicated array. Its kernels $H_I(G)$
always use the **original** links $U$ and $G=mD_m^{-1}$.
These kernels can be correlated across every child.

For nonnegative tag radii $r_i$ with total at most $R$,
use $\|\cdot\|_r$ for the sum of absolute ordered coefficients
weighted by the products of their radii. For coefficients
which are measures use variation mass in place of modulus.
Let $\nu$ be the joint coefficient measures of $H$ on $W$
in the original vacuum. For every fixed $R<\infty$ and
all sufficiently large cutoffs,
$$
 \boxed{\begin{aligned}
 \mathbb E_m\|H-H^0(W;U)\|_r
      &\le C_R\beta^{-1/128},\\
 \left\|\nu-\big(\mathbb E_m H^0(g;U)\big)\,dg\right\|_r
      &\le C_R\beta^{-1/128}.
 \end{aligned}}                                                      \tag{3}
$$
The expectation in the second line integrates only $U$.
The constants may depend on the fixed graph, widths and box.
The bounds are uniform over the deterministic lists, values
and radii. They extend to countable lists of summable radii.
This localizes every ordinary excess. It leaves its size on
an equal child as a separate question.

## 2. Comparison on the very same field

For all mixed entries we have
$$
 \mathbb E_m|M_{ij}-M^*_{ij}(W)|^2
           \le C(aP+1/P+\ell^{21}\beta^{-1/16}),\qquad
                              P=\lceil\beta^{14}\rceil.             \tag{4}
$$
Indeed in frames §§2–3 the mixed weight is a sum over **one**
site. The two descending tails cancel exactly. The two equal
orderings in the other cases give the indicated connector
or a moving unpaired axial segment. For different orderings
the six-run displaced $x$ segment or the last part of the
time line against the tree supplies the unpaired segment.
The discarded boundary layers and divisibility condition
cost $C(aP+1/P)$, including both arguments of the square.
Coincidence with the second site's lines costs $CaP$ since
its paths have at most $C(1+\log(1/a))$ runs and a coincidence
fixes a varying coordinate. On the rest apply frames (4)
to a product on at most $C\ell$ lines in the selected window.
All weights in these estimates use only the pointwise bound.
The only use of the original Lipschitz assumption in this
calculation was the final quadrature for a deterministic
connector. Keeping the sum above omits that quadrature.

For commuting even exterior elements $E,E'$ the difference
of their exponentials has norm at most
$\|E-E'\|_r\exp(\max(\|E\|_r,\|E'\|_r))$, by integration on
the straight segment and submultiplicativity. Both exponents
in (1)–(2) cost $C R^2(1+a/m)$. By (4), Cauchy–Schwarz and
rows (4), their expected difference in norm is at most
$$
        C R^2(1+a/m)\ell^{21/2}\beta^{-1/64}.
$$
Here $\sum_{i<j}r_ir_j\le R^2/2$ with the sum over tag pairs.
As $a/m\le\sqrt{\ell}$, the product of the logarithmic
factors and $\exp(C_R(1+\sqrt{\ell}))$ divided by
$\beta^{1/128}$ tends to zero. This proves the first line
of (3). Its pushforward to the gauge array costs at most
the same, even when the bounded test of $W$ differs for
each coefficient.

## 3. Independent observations in the comparison

We prove the extra assertion needed to detach the gauge
array **also from** the surviving ordinary coefficients.
On every edge of $W$ select the $L=\lceil\beta\ell^2\rceil$
bonds preceding its last bond. They lie in the final
width-$u$ child traversed on that edge, where $u=b/k$ in
rows §2. Trim the last $L+1$ layers of every child in every
axis in the data of $N^0$ only. The squared norm removed
is at most $CL/u$ by the site bound and number of parents.
The resulting error in any entry of $N^0$ is at most
$C\sqrt{L/u}$ by the contraction bound, uniformly also for
every replacement array. The same exponential difference
bound pays for trimming and restoring the entire series,
at cost $C_R(a/m)e^{C_R(1+a/m)}\sqrt{L/u}$. This is smaller
than any inverse power of $\beta$, since $b$ grows exponentially
in $\beta$. Lower paths now avoid every selected interval.

Use a product of $p\ge1$ trimmed entries of $N^0$, and any
bounded function of $W$ of modulus at most one. Each entry
is an average over an independent list of auxiliary Haar
rotations at the children, as in [diagonal §2](overlap_thermal_probe_diagonal_dec24.md).
Use only the lower paths, these auxiliary rotations and
the external transports $g_{i,X}$. Different parents also
have independent auxiliary rotations, so off-parent
and off-child terms disappear. Use **fresh** such lists
for different entries before comparing. The column norms
are at most a box constant regardless of these rotations.
The transverse line count per path is at most $C\ell$
by passage §3 and the bounded list of external edges.
The number of designated products is fixed.

The replacement proof of [products §§1–2](overlap_thermal_probe_products_dec24.md)
then costs at most
$$
                  C^p(1+p)^2\ell^{21}\beta^{-1/16}                 \tag{5}
$$
for the expectation of this whole product. In detail,
use the two terms in passage (5) in each factor, at most
$2^p$ terms with coefficient modulus at most one. Conditional
independence of $p$ Gaussian probes at the original field
gives second absolute moment at most $C^p$ on both completions.
The divergence with these probes is bounded by $1+p$ times
the single-probe bound. The polynomial in the reveal
probability has degree at most $C p\ell$ plus the fixed
array length. The square root of the information cost,
the endpoint evaluation and the product moment therefore
suffice for (5), including the fixed number of replacements.
The final good-bond comparison is made after the Gaussian
integrations, so costs at most $C^p$ times the variation
error there. For $p=0$ use [gauge (2)](overlap_thermal_rows_gauge_dec23.md),
blob **2decb415dbfb49fcade8038dcfcde7b4dcac35b5**, with
the fixed array length.

Expand the exponentials of the mixed and ordinary parts
separately. At orders $l,p$ the $l$ mixed entries are bounded
functions of $W$ with cost $C^l$ and can be included in the
test. Sum their ordered pair weights and those of the $p$
ordinary entries before using (5). The total cost in weighted
variation over all coefficients is at most
$$
 C\ell^{21}\beta^{-1/16}
 \sum_{\substack{l,p\ge0\\\text{exponential orders}}}
            \frac{(C R^2)^l(C R^2 a/m)^p(1+p)^2}{l!\,p!}
       \le C_R\ell^{21}\beta^{-1/16}(1+a/m)^2 e^{C_R(1+a/m)} .
$$
For this upper bound one can drop restrictions forbidding
repeated tags. The terms with overlapping indices in the
actual multiplication are zero. This proves the second
line of (3). Finite-subset exhaustion proves both estimates
on summable lists using monotone convergence of the sums
of absolute values. For a change of graph apply the
deterministic projection or multiplication of edges to
both measures. The same Haar variable is kept in every
use of a subdivided edge, with the inverse for its reverse.

## 4. What vanishes without a diagonal estimate

For the restriction to lists where distinct ordinary tree
tags have supports at distance at least $au$ from each
other, (2) is the exponential of $M^*$ alone. Thus (3)
proves vanishing of the full ordinary excess in weighted
variation on this restriction, for any number of tree tags.
More generally the part of the series on subsets having
a tag isolated from **every** other tag by at least $au$
has norm at most the error in (3). In the comparison every
pair involving that tag is zero. This includes a fixed
separated physical insertion with all other supports away
from it, even when the other insertions coincide freely.
For Lipschitz profiles one may replace the discrete mixed
entries by the integrals of frames (2), paying at most
$C_R a\,e^{C_R(1+a/m)}$ by quadrature and the same comparison.

For unrestricted ordinary coincidences (3) bounds the
difference only. The direct norm bound on (2) is still
$e^{C_R(1+a/m)}$, which is not uniform at $m=a/\sqrt\ell$.
In the kernel of $D$, $G$ equals one. Four kernel slots
give $m^2$ in the positive-mass vacuum and two inverse
pairs can cancel both powers in the numerator. They are
included in the comparison, with no assertion that their
integrated contribution is small. No zero-mass division
or change of the sea mass has occurred.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
