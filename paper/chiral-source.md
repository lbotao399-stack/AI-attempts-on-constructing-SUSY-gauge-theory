# Which November integral is reflection positive?

[The original SU(5) proof](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Park.lean#L58-L86) selects
a sequence of finite times and one coefficient of a local subtraction.
[The two-kernel check](#what-the-kernels-checked) covers its finite
proof terms. Its integrand includes a random frame and a finite fermion evolution.
The [SU(2) article](main.tex) integrates a single adjoint Majorana
field with a fixed pairing and a spectral sign. This distinction
matters even for the vacuum.

| Input | What the source proves | What changes for the gluino |
|---|---|---|
| [Color](#color-and-pairing) | The center forbids a gauge-invariant mass. | Gauge invariance permits it. [The chiral rotation](sources.md#axial-rotation) acts on the weight. |
| [Occupied line](#three-different-nonvanishing-statements) | A continuous unit vector on the moving line. | The [reference overlap](flat-modes.md) can vanish. |
| [Positive form](#the-integral-before-division) | Positivity before division, and strict positivity of the vacuum at selected parameters. | [Positive auxiliary form](reflection.md) with [strictly positive vacuum](auxiliary.md) for every real mass at positive time. [Negative physical test](reflection-test.md) at finite cutoff. |
| [Changing the measure](#the-estimate-needed-after-division) | The argument in §125.2 requires estimates on **two** histories. | The two interacting estimates remain open. |

## Color and pairing

[§116](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=926) uses three copies of
$\bigwedge^2\mathbb C^5\oplus\overline{\mathbb C^5}$. In
[Indices.lean](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Matter/Indices.lean#L11-L49),
let $T$ act on a space of dimension $n$. Its induced Lie algebra
action on the exterior square is the restriction of
$T\otimes1+1\otimes T$. The flip on the tensor square interchanges
the two factors. The trace of $(X\otimes Y)$ times that flip is
$\operatorname{Tr}(XY)$. Applying the antisymmetric projector gives

$$
\begin{aligned}
\operatorname{Tr}\bigl(\mathrm{gen}(T)^2\bigr)
 &=\tfrac12\bigl(2n\operatorname{Tr}T^2
      +2(\operatorname{Tr}T)^2-4\operatorname{Tr}T^2\bigr),\\
\operatorname{Tr}\bigl(\mathrm{gen}(T)^3\bigr)
 &=\tfrac12\bigl(2n\operatorname{Tr}T^3
    +6\operatorname{Tr}T\operatorname{Tr}T^2-8\operatorname{Tr}T^3\bigr).
\end{aligned}
$$

These are **quad_gen** and **cubic_gen**. For traceless
anti-Hermitian $T$ the conjugate generator is $-T^T$.
At $n=5$ the coefficients of the quadratic and cubic traces are
$3(3+1)=12$ and $3(1-1)=0$. The [adjoint calculation](november.md#color-and-masses)
gives $4$ and $0$.

For the primitive central fifth root $z$, the two charges in
[no_mass](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Matter/Mass.lean#L32-L49) are $2,4$. A bilinear
acquires $z^4,z^6$ or $z^8$, none equal to one. The pairing in
[full_laws and full_cong](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Matter/Pair.lean#L47-L59)
depends on a **unit vector** $u$. It is symmetric, unitary,
of determinant one and transforms by congruence under joint
transformation of $u$ and both matter slots. Holding $u$ fixed
would remove the symmetry used in this calculation.

## Three different nonvanishing statements

1. **Wilson gap.** For covariant unitary shifts $T_i$ with
   $\|T_iT_j-T_jT_i\|\le e$ in distinct directions,
   [gap](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L198-L213) gives $H_W^2\ge(1-30e)1$.
   At $e=1/60$ this gives $1/2$. The [series](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Series.lean#L72-L78)
   uses $\|H_W\|\le16$, hence $\|1-H_W^2/256\|\le511/512$.
   For the positive spectral projector $P$ and integer $k\ge0$,
   [locality](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Local.lean#L132-L150) bounds entries beyond
   distance $1+2k$ by $256(511/512)^k$. Two admissible fields agreeing
   in that radius give an entry difference at most $512(511/512)^k$.
   These distances count matter hops. [The two-link estimate](regulator.md)
   supplies the cap for this article.
2. **Occupied vector.** For each sufficiently large block size $B$,
   [orbit](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Phase/Global.lean#L90-L96) chooses a positive plaquette
   threshold valid for all the volumes and cuts in the construction.
   [Guard](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Cubes/Refine.lean#L62) requires the bound in both
   the defining and matter representations on the fine lattice.
   In [Room](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Phase/Design.lean#L14-L18) a fine threshold $e$
   satisfies $256e\le1/60$, using the upper bound in
   [Guard.children](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Cubes/Refine.lean#L65-L66) on the matter lattice.
   [Sea](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Fock/Line.lean#L79)
   says that the line projector fixes the vector and its norm is one.
   The vector is continuous on that set and gauge covariant.
   [The phase calculation](frames.md) explains the construction.
3. **Overlap with the reference plane.** For the positive
   chirality projector $A=(1+\gamma_5)/2$ and overlap operator
   $D=(1+\gamma_5\operatorname{sign}H_W)/2$,
   [overlap_action and gw](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L44-L64)
   give $DP=AP$ and $\gamma_5D+D\gamma_5=2D\gamma_5D$.
   At **identity links and antiperiodic seams**,
   [periodic_K](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Bare.lean#L73-L92) gives a partial inverse
   $J$ satisfying $(DP)J=A,\ J(DP)=P$. Each [momentum](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Anti.lean#L12-L13)
   has coordinates $(2k_i+1)\pi/N$ modulo $2\pi$ on matter side $N$.
   The [free symbol](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Symbol.lean#L44-L46) has scalar
   $\mathrm{bare}(p)=-1+\sum_{\substack{i=0,\ldots,3\\\text{axes}}}(1-\cos p_i)$
   and positive energy
   $\mathrm{wave}(p)=\sqrt{\mathrm{bare}(p)^2+\sum_{\substack{i=0,\ldots,3\\\text{axes}}}\sin^2 p_i}$.
   Set $\mathrm{scale}(p)=(1+\mathrm{bare}(p)/\mathrm{wave}(p))/2$
   as in the source. Vanishing would require all sines zero and
   the Wilson scalar negative. A component $\pi$ already gives scalar
   at least $-1+2=1$. The zero momentum is absent. Thus
   [the two compressions](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Symbol.lean#L142-L159)
   $APA=\mathrm{scale}(p)A$ and $PAP=\mathrm{scale}(p)P$ give
   $J=PA/\mathrm{scale}(p)$ mode by mode.
   This argument is specific to the free field.

A unit vector can be orthogonal to the reference vector even when
$H_W$ has a gap. The [four-insertion example](flat-modes.md) tests
this distinction on the adjoint lattice.

## The integral before division

At volume label $m$ the [two sides](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Cubes/Axis.lean#L9-L10)
are $4mB$ for gauge links and $2mB$ for matter.
Let $x$ collect the links and frame draws.
[The law](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Merged.lean#L48-L50) is the product
probability measure **wheel**. In [rawE](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Radial.lean#L11-L16)
take $F(x)$ to be an operator on the exterior algebra.
In [the notation of (125.4)](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=1008), $a$ here denotes the
coefficient of the subtraction (**knob**). The pairing $C$ uses the
frame in $x$. In [the local block](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Slow.lean#L44-L56)
the spin factor is the direct sum of two real skew matrices
$\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.
Its tensor product with the symmetric color pairing makes $C$
skew unitary. The [pair state](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Fock/Pairs.lean#L13-L16)
$\mathcal P(C)$ is the exponential of the corresponding creation
quadratic with factor $1/2$ on the empty wedge. Fill the positive
spin slots and multiply by the Pfaffian of their compression of $C$
to obtain $\Omega_+$. [That phase](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Reference.lean#L63-L70)
has modulus one and is unchanged by determinant-one color congruence.
Consequently $\langle\Omega_+,\mathcal P(C)\rangle=1$.
The integral is

$$
\int_{\mathrm{TallyR}}
 \mathrm{net}(x)e^{-a\,\mathrm{cabin}(x)}
 \left\langle \Omega_+, F(x)\,\Gamma(e^{tH_W})\mathcal P(C)
 \right\rangle\,d\mathrm{wheel}(x).
$$

[The support](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Sides.lean#L36-L49) imposes **Guard**
and excludes zeros of **net**, the frame density times the gauge
weight. [The exponent](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Mir/Program.lean#L17-L22) sums the
symmetrized local subtractions. The [Trip average](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Mir/Group.lean#L13-L25)
sums over mesh translations and independent axis flips, conjugating
the scalar for an [odd number of flips](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Mir/Group.lean#L62).
[Page 1009](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=1009) also names signed permutations and charge
conjugation in the mesh average. Identifying the two subtractions
would require a proof that the additional averaging leaves this
value unchanged. The ket evolves each wedge slot by
$e^{tH_W}$. Neither this evolution nor the subtraction can be
dropped when identifying the measure.

For a fixed axis, [OfferedF](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/View.lean#L14-L19)
requires continuity, dependence only on [the selected links and frame
coordinates](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Paste.lean#L16-L18) and values in a fixed
[parity sector](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Fock/Dom.lean#L11-L18) on that half. At the
cut for this axis, **fiscal** inserts

$$
\mathrm i^q\,\theta(F(\mathrm{Pbar}\,x))\,F(x),
\qquad q=0\ \text{for even},\quad q=1\ \text{for odd}.
$$

Here **Pbar** reflects the sample. The antilinear fermion reflection
$\theta$ [preserves product order](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Fock/Sphere.lean#L13-L21)
by conjugating entries and then applying unitary conjugation.
The extra $\mathrm i$ for an odd insertion compensates the exchange
sign. [crossing_nonnegative](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/View.lean#L96-L100)
assumes the scale and budget estimates and $t\ge0$. It holds for
every real $a$. [displacement](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Reuse.lean#L65-L72)
moves the plane and restores the seam by unitary conjugation.

### From continuous to bounded measurable coefficients

This is a separate finite-volume argument for the bounded Borel
insertions in the same local coordinate algebra. Project the sample
to the coordinates in **NorthOf**. Completing the other coordinates by
any fixed values gives a continuous section. A local Borel function
therefore factors through a Borel function of the projected sample.
The sector of the finite fermion algebra is a linear subspace. In a
fixed basis of that subspace approximate each coefficient in $L^2$
of the projected law by continuous functions. Indeed on a compact
metric space, regularity sandwiches a Borel set between a compact set
and an open set with arbitrarily small difference in measure. A
continuous cutoff between them approximates its indicator. Finite
linear combinations suffice.

Write $F_j$ for the resulting continuous local operators. The norm
$\|\cdot\|_2$ below uses the operator norm inside the integral over
**wheel**. [Reflection preserves this measure](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Merged.lean#L48-L50)
and $\theta$ preserves the operator norm. On the indicated support,
the scalar and the norms of the two state vectors are bounded at
fixed parameters by the [finite bounds](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Radial.lean#L20-L62).
Let $K$ bound the product of those three absolute values or norms.
Subtract the two products, changing one factor at a time.
Cauchy–Schwarz bounds the difference of the two integrals by

$$
K\|F_j-F\|_2\bigl(\|F_j\|_2+\|F\|_2\bigr)\longrightarrow0 .
$$

Thus the sign passes to these insertions at fixed volume.

### Which vacuum values are positive?

Let $Z_m(t,a)$ be **rawE** at the identity insertion for volume
label $m$. At $(0,0)$ the reference coefficient of the pair state
is one. [empty_pos](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Regular.lean#L25-L59) uses a
positive-measure set near identity links to rule out zero.
The reflected identity gives $Z_m(t,a)\ge0$ for $t\ge0$.

For each $m$, [analytic_f](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Analytic.lean#L74)
gives real analyticity separately in each variable. The nonzero set
of $a\mapsto Z_m(0,a)$ is open and dense, since a zero interval
would force $Z_m(0,0)=0$. Intersecting these open dense sets for
countably many volumes gives a common $a$ in $(1-r,1)$ for every
$r>0$. Fix that $a$. The same argument for $t\mapsto Z_m(t,a)$
gives [covered](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Regular.lean#L70-L88),

$$
\exists a\in(1-r,1)\quad
\forall k\in\mathbb N\quad \exists t_k\in(k,k+1)\quad
\forall m\qquad Z_m(t_k,a)>0.
$$

[regulated](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Park.lean#L58-L86) first fixes two
positive tolerances, then takes $B$ sufficiently large and the
plaquette threshold sufficiently small and positive depending on
$B$. The choice above is available at every real $\beta$ and
$r>0$. **Works** gives integrability for continuous tests, unit
vacuum, gauge invariance and positivity of the specified normalized
squares. This selection supplies neither the endpoint $a=1$ nor
the prescribed time $\lceil(\log x_{n_k})^2\rceil$ of (125.4) at
bare depth $n_k$, where $x_{n_k}$ is the comparison inverse coupling.
At those parameters the crossing inequality still gives a nonnegative
unnormalized square for the Lean **Trip** subtraction.

## The estimate needed after division

The next deduction checks [(125.8)–(125.11)](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=1017)
**conditional on** the common histories in that argument. The
finite theorem **regulated** does not construct them.

Consider the manuscript's **admissible even** local insertions at
fixed resolution $s$. Keep a plane $p\in 4B\mathbb Z$ and a fixed
positive-side support in $x_j\ge p+b$ in the normal direction $j$.
Here $b$ is a margin larger than the separation range of the transfer
kernels. In a finite box the support must clear the other plane too.
For (125.8) the two half insertions must use disjoint random draws
conditional on the same fine links. A transfer of ratio $L$ with
range $Lb_1$ sends distance $b$ from a plane to distance at least
$Lb-Lb_1$. Taking $(L-1)b\ge Lb_1+1$ keeps the required margin.
With reflection covariance and the [independence of the reads](repair-law.md),
the conditional expectation of the product is the product of the two
conditional expectations, in reflected order. One keeps the entire
word on each side together. Separate draws for its individual letters
would generally change the answer. The undivided integral identity
[(118.17)](transfer.md) carries the square to the bare auxiliary
integral. There the sign follows from (125.3).

In (125.9) $f$ is the physical density and $\widetilde f$ is the
auxiliary density, each with its own field-independent factor removed.
Their vacuum coefficients $d,\widetilde d$ result from integration
against the same unit bra and probability measure. For period label
$M=M_i$, the gauge spacing is $1/(2L^s)$ in units of the reference
matter spacing. The volume in gauge sites is $V=(4BML^s)^4$. Suppose

$$
\begin{aligned}
|d|&\ge e^{-w_s V},&
\|f/d\|_\infty&\le e^{c_s V},\\
\|\widetilde f-f\|_\infty&\le\delta_{s,i,k},&
\delta_{s,i,k}&\le A_s e^{D_sM^4} 2^{-J_k}.
\end{aligned}
$$

Here $i,k$ label period and cutoff, $J_k$ ends the common part
of the flow and the constants are nonnegative and independent of
$i,k$. We restrict to depths beyond **both** onsets in Lemma 125.2.
In [(123.1)](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=995) the threshold may depend on the period.
The last inequality is (125.9). The factor $2^{-J_k}$
comes from two discrepancy bounds. In the units of (123.8) the
interaction at level $h$ is measured in $w(x_h)$ and the coupling
in $r_h=x_h/(1+\log x_h)^{30}$. These radii increase. For the
shift budgets $d_j=D(x_j)$, [(122.2)](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=990) gives

$$
\sum_{\substack{0\le j<h\\\text{flow steps}}}d_j
\le r_h\sum_{\substack{0\le j<h\\\text{flow steps}}}
             \frac{d_j}{r_{j+1}}\le \frac{r_h}{400}.
$$

The initial interaction difference is at most $2/1000$ in its units.
Common centers and target give an initial coupling difference at most
$2/400$ in its units. If both discrepancies are bounded by $\eta$,
the step estimates give $(\eta+\eta)/4=\eta/2$ for the interaction
and at most $200\eta/400=\eta/2$ for the coupling. Starting from the
looser bound 2 and iterating $J_k-s-1$ times gives $2^{s+2}2^{-J_k}$.
To obtain (125.9) one also needs the density estimates. Telescoping
over $V$ sites costs $V$ times the exponential bound for the other
factors. The inequality $V\le e^V$ absorbs that cost. Neither the
contraction nor these bounds follow from the finite sign.

As soon as $\delta_{s,i,k}\le e^{-w_s V}/2$,

$$
\begin{aligned}
|\widetilde d-d|&\le\delta_{s,i,k},&
|\widetilde d|&\ge e^{-w_s V}/2,\\
\frac{\widetilde f}{\widetilde d}-\frac f d
 &=\frac{(\widetilde f-f)-(\widetilde d-d)(f/d)}{\widetilde d},\\
\left\|\frac{\widetilde f}{\widetilde d}-\frac f d\right\|_\infty
 &\le 2e^{w_s V}(1+e^{c_s V})\,\delta_{s,i,k}\\
 &\le4A_s\exp\!\left(
 [D_s+(w_s+c_s)(4BL^s)^4]M^4-J_k\log2\right).
\end{aligned}
$$

The modulus is essential if the compensated vacuum is complex.
The raw auxiliary vacuum is nonnegative by reflection. Its
compensating factor is nonzero, so the lower bound makes the
raw vacuum strictly positive.

At fixed $M$ the upper bound tends to zero as $J_k\to\infty$.
In the growing boxes of the manuscript, $M^5\le n_k$ and
$J_k/n_k\to1$ for cutoff depth $n_k\to\infty$. Eventually
$J_k\ge n_k/2$ and

$$
[D_s+(w_s+c_s)(4BL^s)^4]M^4
\le [D_s+(w_s+c_s)(4BL^s)^4]n_k^{4/5}
\le \tfrac14 n_k\log 2.
$$

This proves the smallness condition as well as a final bound
$4A_s\,2^{-n_k/4}$ on the allowed range. The growth condition alone
cannot guarantee the period-dependent onset. Both readings use the
same repaired field $W_s(x)$, sampling law and insertion, so the
error for a bounded test costs at most its norm times this bound.
Apply the estimate to the square of any fixed linear combination
of the admissible even words. Its auxiliary reading is nonnegative,
and the far plane eventually clears all the supports as $M$ grows.
If the physical entries converge on this sequence, the limiting
matrix is positive semidefinite as in (125.11). This deduction
does not extend the odd bare inequality to an odd limiting field.

For the adjoint integral the [finite Gram argument](reflection.md),
[finite-time vacuum sign](auxiliary.md) and [separate vacuum constants](reviews/afae13933-steps05-30.md)
still leave the physical histories, the mass fit and the estimates
on the actual renormalized insertions to prove.

## What the kernels checked

[The driver](check_chiral_source.py) verifies the committed inventory
at [986dd35e0](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0).
The three imports **YM.CF.Matter.Mass**, **YM.CF.Lattice.Bare**
and **YM.CF.Reflect.Park** reach 167 project modules, including
every source in Matter, Operator, Lattice, Cubes, Fock, Phase and
Reflect. This includes the original **PairGauge** and **North**
files removed by the [adjoint port](../formal/upstream.json).

The driver recompiles those sources into an empty directory with
Lean 4.32.0 at trust level zero. It uses the pinned package builds.
Neither the port nor any prebuilt November module is on the search
path. [ProofNames.lean](ProofNames.lean) reads all theorem declarations
with non-internal names in those modules, including generated equations.
It rejects project axioms. One equation for **hop** occurs three
times and one congruence for **projector** occurs twice. The types,
proof bodies, universes and mutual declaration lists agree for every
repetition. Each distinct name is submitted once.

| Check on 30 December 2026 | Result |
|---|---:|
| Theorem occurrences | 2,662 |
| Distinct roots | 2,659 |
| Declarations checked from an empty Lean environment | 63,800 |
| Modules contributing proof terms, including packages and Lean | 2,042 |
| Project modules contributing proof terms | 167 |
| Bytes in the fresh export | 492,296,984 |
| Export records accepted by con-ron in verified mode | 62,322 |

The sorted list of module and theorem names has SHA-256
**866ee767d65fa30832fb3033dd0f354c78415bbae08c6561287e639f22413ff8**.
The export has SHA-256
**c4163ac4e2458d8244328a52e06ebe6c6c53d6539608116ba8ed34a39697834a**.
Only **propext**, **Quot.sound** and **Classical.choice** occur as
axioms. With the [toolchain and checker paths](verification.md#reproduce-the-checks)
run

```sh
python3 -I -B paper/check_chiral_source.py "$work" "$exporter" "$checker"
```

To follow individual theorems into the adjoint proofs, add **--compare**.
[Two examples](ported-terms.md) show what the comparison detects.

The measurable extension and the conditional calculation after
division above are written arguments. This replay does not include
the November continuum theorem or give credit for Step 5.
