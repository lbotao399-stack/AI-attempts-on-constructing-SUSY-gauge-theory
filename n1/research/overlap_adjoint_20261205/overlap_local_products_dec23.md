# On-site gluino polynomials at physical dimensions in the overlap measure

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap D03 at E12 and E13.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Input main **00d1a3d875e79488892d25e3a7ff12dd6283150f**.
Work in [the adjoint overlap directory](./).
Use [the overlap target, November polarity and same-mass convention](overlap_current_products_target_dec23.md)
and [the skew polynomial (1)](overlap_current_products_extension_dec23.md)
at **e4d778e78c428c64872c80ab58a608a151d03166**.

## 1. Operator family and finite construction

Use the original positive Majorana exponent, antiperiodic time spin,
$Z_m$, $g^2=4/\beta$, $a=(32b)^{-1}$ and the slowly growing periods
of [the physical probes](overlap_edge_target_dec23.md).
Keep $\beta^{-1/4}\le m\le1$ throughout. Retain all equations,
ordinary gluinos, explicit clovers, their six-run paths, the
quadratic equation correction and the bounded terminal test $h(W)$.
Use no ordinary–clover Taylor operations here. Add arbitrary fixed
lists of vertices
$$
       a^{4-3q/2-2s}g^{-s}
          \ T\big(\lambda(x),\ldots,\lambda(x); F_p(x)^{[s]}\big),
        \qquad 1\le q\le12,\qquad s=0,1 .                           \tag{1}
$$
These are multilinear invariant contractions of $q$ ordered gluinos
at the same position in the original adjoint colors. For $s=1$
include one curvature on a positive plane $p$ in this invariant
tensor, and for $s=0$ omit that slot. All spin components and tensor
combinations are allowed. In particular the undifferentiated
bilinear has site weight $a$, a cubic $a^{-1/2}$, and the original
current $a^{1/2}/g$. There are twelve Grassmann components at a site.

Use the finite slot operation of
[local products §§2,5](../november_majorana_transfer_20261201/wilson_local_products_dec23.md)
at **1f922f96d6435f9b906050c20edbad75cfece5bf**,
blob **0137764e9522797a9e63f1f2748f64180c3934a3**. Only its
algebra and test operations are used. In every chosen pair insert
the actual overlap polynomial $P$ of current extension (1),
approximating **$-D_m^{-1}C^{-1}$**, with the prescribed row
projections. This sign is inside the covariance. The inclusion
and exclusion signs are separate.

Explicitly, for a partial matching $H$ of the ordinary slots and
the slots of (1), contract in exterior order and multiply the test
by
$$
                  C_H=\sum_{F\subseteq H\ \mathrm{edge\ subsets}}
                                (-1)^{|H|-|F|}R_F .               \tag{2}
$$
The graph of $F$ is on the independent positions of the fields.
An internal loop at one vertex sets $R_F=0$. Otherwise take the
product over its disjoint nontrivial components. Use identity on
an ordinary pair. For any component with $t$ vertices, $e$ edges
and $z$ vertices of type (1) put $j=3e+2z-4(t-1)$. Use identity
for $j<0$ and otherwise subtract the total Taylor polynomial
through $j$ in all displacements from the common centroid, exactly
as in the cited formula (2). The count $z$ includes the undecorated
vertices. Unused labels contribute identity. Sum all partial
matchings including the empty one, keeping every unused field
in the actual integral. This includes the individual Wick terms.
All extra kernels are covariant and use only links in neighborhoods
of radius $C\beta^5$ in fine steps, by
[segments §1](overlap_edge_segments_dec23.md). The finite inverse
and cancellation argument of local products §5 applies unchanged:
removed slots stay unavailable, connected extensions involving
a new edge are supported at physical distance at most
$C_Q a\beta^5$ for $Q$ odd slots before matching. No interchange
of two jets on a common argument is assumed.

## 2. Convergence with the actual thermal links

Let $Q$ count all ordinary gluinos and all gluino slots in (1),
$k$ the number of equations, $d'$ the number of independent
positions and $M=8d'+3Q+4$. With $\mathcal I_{\rm loc}$ denoting
the prescribed reading, one has
$$
 \boxed{\displaystyle
 \left|\mathcal I_{\rm loc}(\Phi;h)
    -\left(\int h\,dg\right)\mathcal J_{\rm loc}(\Phi)\right|
                 \le o(1)\|h\|_\infty\|\Phi\|_{C^M}.}              \tag{3}
$$
Here $dg$ is the product probability Haar on the observed grid.
The only nonzero terms require $k=Q$. Use all equation-first
bijections onto the ordered slots with sign
$(-1)^{k(k-1)/2}\operatorname{sgn}(\pi)$ for permutation $\pi$,
and **$-C^{-1}$** for each mixed spin contact. For an ordinary
pair retain the inverse color metric. At each vertex identify
all equation partners there and place the equation colors in
the tensor in order. A remaining curvature is in the common
corner frame of these partners. Pair the resulting and explicit
clovers by the inverse color metric and $K(p,q;0)$ of
[placements §4](overlap_edge_placements_dec23.md), with zero for
odd total clover degree. Identify all paired arguments on the test.
Integrate one physical four-volume per final position. This
defines $\mathcal J_{\rm loc}$ including all permutation signs.

To prove (3) expand the actual equation correction and all mixed
contacts exactly, before using a local polynomial. The positive
mass bound gives $\|D_m^{-1}\|\le1/m$ on the entire support.
By segments §1, at specified sites the remaining field contractions
can be replaced by $P$ with an error of at most
$C\beta^D e^{-c\beta^2}$ at fixed order. The additional factors
already present in (2) cost powers of $\beta$. The total number
of placements and absolute physical weights cost at most a
fixed power of $N$, with $\log N\le C\beta$, so the total error
is negligible. For each final matching $G$ of the remaining
gluinos every $H\subseteq G$ is possible and its exterior sign
is the same after the other pairs are removed. Accordingly the
test multiplier is $\sum_{H\subseteq G\ \rm edge\ subsets}C_H=R_G$.
In particular all loops disappear. This cancellation is in the
original mass-$m$ measure.

A fully hit vertex of (1) has weight $a^4$ for $s=0$ and
$a^2/g$ for $s=1$. Its $q$ equation transports are identical.
Invariance removes all of them after rotating any remaining
curvature into their frame. For a connected component with
$z\ge1$ and $t\ge2$ choose one center at cost $Ca^{-4}$.
All other locations are at polynomially many fine offsets since
$P$ has range $C\beta^5$. If $w$ vertices actually carry
curvature, the total position and weight cost before jets is
$$
       C\beta^D a^{4(t-1)-3e-2w}
                          =C\beta^D a^{-j+2(z-w)} .                \tag{4}
$$
Indeed an equation meeting a vertex cancels the $a^{-3/2}$
of one gluino there, leaving exactly $2e$ unhit slots. For
$j\ge0$ the Taylor gain is $(Ca\beta^5)^{j+1}$ by the integral
remainder. Otherwise (4) already saves at least a power of $a$.
Sum the positions of these components first.

Use [placements (1)](overlap_edge_placements_dec23.md) on the
remaining ordinary pairs and the transported clovers. All
previously selected paths are now fixed extra sinks as in
[breaking §6](overlap_edge_defect_dec23.md). Each has at most
six monotone runs of total length at most $4b$. A fixed number
of such paths adds at most $Cb$ to the grid length in the
noncycle estimate. On an independent long segment avoid the
bounded number of neighborhoods for the additional polynomial
entries, using their original unexpanded bounds and segments §§2–3.
Each ordinary pair has two surplus factors $a^{1/2}$ above the
counted $a^2$ per transported site. The disjoint remainders need
at most $3Q+2d'$ derivatives. Hence every term with an unhit slot
after (2) costs at most $C a\beta^D\|h\|_\infty\|\Phi\|_{C^M}$.

With every slot hit, only the empty matching remains. Free
$a^4$ quadratures cost at most $Ca$ times one derivative in
mesh error, up to powers of $\beta$ by the same placement bound.
Use placements (3) with no ordinary or equation rows on the
remaining clovers. The contact evaluation of the joint test
uses only the chain rule. This proves (3) at all fixed orders.
On the common current and elementary list the additional
current–ordinary jets in this prescription have vanishing
difference by [current extension (5)](overlap_current_products_extension_dec23.md),
since every such edge has positive net power there.

## 3. Necessity beyond the individual field subtractions

Let $\Gamma=\mathrm{chir}$ from [the literal measure §§1–2](measure_and_chiral.md).
Form the physical $O(f)$ with site weight $a$ in a smooth real
test $f\ge0$ from $\lambda^T C\Gamma\lambda/2$, using only the
individual Wick subtraction with $P$. Use terminal test one.
Before the additional **two-position** terms,
$$
       \boxed{\displaystyle
       -a^2\operatorname{Re}\langle O(f)O(f)\rangle_m
                 \ \ge\ 6\int_{\mathbb R^4} f(X)^2\,d^4X-o(1) .}  \tag{5}
$$
Indeed the errors in replacing the individual subtractions by
their exact same-mass contractions are negligible by §2. The
two cross pairings of the skew bilinears give
$-\operatorname{tr}(\Gamma D_m^{-1}(x,y)\Gamma D_m^{-1}(y,x))/2$
since the two covariance minus signs cancel. By the original
$\Gamma$-Hermiticity this is
$-\|D_m^{-1}(y,x)\|_{\rm HS}^2/2$ in the spin-color metric.
On the overlap circle $\operatorname{Re}D_m^{-1}\ge1$ by
[the scalar fraction in residue (1)](overlap_current_products_residue_dec23.md)
and spectral calculus. At $x=y$ the twelve diagonal entries thus
give squared norm at least twelve. Keep those terms alone, with
weights $a^4 f(ax)^2$ after the displayed scaling. The positive
law gives (5), including equality in the limit at $m=1$.
In (3) the prescribed value tends to zero for these two
bilinears alone. Individual Wick subtraction cannot replace (2).

All results are for the stated physical probes on the positive
bare interval with $m/a\to\infty$. There is no passage in (3)
or (5) to the original massless vacuum, no prescription for two
curvatures in the same vertex and no separated interaction claim.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
