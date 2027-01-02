# A negative reflected norm for the massless overlap measure

[The two reflection planes](reflection.md) · [Free spectrum](large-fields.md#free-pfaffian-without-a-volume-dependent-minimum-eigenvalue) · [Exact arithmetic](check_holonomy.py) · [All even periods](reflection-modes.md) · [Scope review](reviews/finite-reflection.md)

**Finite result.** Use the [article's integral](../formal/overlay/Paper/Target.lean)
with any fixed `IsCutoff`, including a positive-type cutoff. Fix an even
gluino period $N\ge4$. At every sufficiently large $\beta$ there is a real
gauge-invariant polynomial $F$ in the fine links, supported on two adjacent
time slices strictly between the reflection planes, with

$$
                     \langle F\,\Theta F\rangle < 0 .
$$

Let $\vartheta$ reflect fine time $x_3$ to $-x_3$, reversing the
orientation of reflected time links. Then
$\Theta F(U)=\overline{F(\vartheta U)}$. Its planes are $0,N$ on the
fine torus of side $2N$. The test may use the whole spatial torus.
Both the threshold for $\beta$ and the polynomial may depend on $N$.
The polynomial may depend on $\beta$ too.

The example concerns **exact** positivity on the gauge-invariant link
algebra. Step 5 asks for a vanishing error for fixed physical fields
on a particular sequence. This example gives no lower bound on that
error and does not decide Step 5.

## Which Pfaffian enters?

Use the orientation of [Step 3](../formal/overlay/Paper/Step03.lean).
The constant Berezin integral at unit mass cancels. On gauge observables
the resulting measure is product Haar measure times the Wilson weight
times

$$
 p(U)=\frac{\operatorname{Pf}(C D)}{\operatorname{Pf}(C)} .
$$

Here $D$ is the massless overlap formed from the two-link products of
the fine links $U$, and $C$ is the fixed charge matrix. On the support
of the weight, $D$ is half the sum of the identity and a unitary.
Thus $0\le p(U)\le1$ since $p(U)^2=\det D$. The denominator after
integration is strictly positive. This density is continuous near
flat fields by the gap in the Wilson kernel. Its product with the
gauge weight is continuous everywhere, including cutoff zeros by
the bound just proved.

Take a flat field with trivial spatial links. Each time link then depends
only on its time coordinate. The product of time links around the torus
is independent of space and has adjoint eigenvalues $1,z,z^{-1}$ with
$|z|=1$. The product of the two-link transports around matter time
contains every fine time link once. In a color with eigenvalue $z$,
the signed translation eigenvalues $t$ satisfy $t^N=-z$.

Write $p_i=(2k_i+1)\pi/N$ for each of the three spatial momenta, with
$0\le k_i<N$. For a given spatial momentum let

$$
 d=3-\sum_{\substack{i=0,1,2\\\text{spatial axes}}}\cos p_i,
 \qquad s=\sum_{\substack{i=0,1,2\\\text{spatial axes}}}\sin^2 p_i,
 \qquad c=\frac{t+t^{-1}}2 .
$$

The Wilson operator has scalar part $d-c$ and squared modulus
$(d-c)^2+s+1-c^2=1+d^2+s-2dc$. The four spin singular values of $D$
have common square

$$
 u(c)=\frac12\left(1+\frac{d-c}{\sqrt{1+d^2+s-2dc}}\right).
$$

The determinant in absolute value contributes $u(c)^2$. The oriented
Pfaffian therefore takes **one** factor $u(c)$ for each color and
momentum. Write $P(z)$ for the product over spatial momenta and
$t^N=-z$ in a single color. It is positive since $s>0$, and inversion
of $t$ gives $P(z^{-1})=P(z)$. The ratio of this Pfaffian to its value
at trivial holonomy is

$$
 K(z)=\frac{P(1)P(z)P(z^{-1})}{P(1)^3}
     =\frac{P(z)^2}{P(1)^2}.
$$

## Eight histories when the gluino period is four

Use $N=4$. Take the positive-half temporal transports
$T_j=\exp(\mathrm i\pi j\sigma_3/8)$ for $0\le j<8$, with $\sigma_3$
the third Pauli matrix. On gluing history $j$ to the reflection of
history $i$, the holonomy is $T_jT_i^{-1}$ up to conjugation. Its
charged eigenvalues are $z_{j-i}^{\pm1}$ for $z_j=e^{2\pi\mathrm i j/8}$.

In the spatial modes $s=3/2$. With $m$ negative spatial cosines we
have $d=3-(3-2m)\sqrt2/2$ and multiplicity $8\binom3m$. The four
time cosines in color $z_j$ are $\cos((8k+4+j)\pi/16)$ for $0\le k<4$.
This gives the following strict bounds.

| $j$ | Lower bound for $10^{14}K(z_j)$ | Upper bound |
|---|---:|---:|
| 1 | 94993221837827 | 94993221837828 |
| 2 | 83651681805535 | 83651681805536 |
| 3 | 73322868782085 | 73322868782086 |
| 4 | 69328740659643 | 69328740659644 |

To reproduce the bounds, reduce each angle to the first quadrant and use
the positive half-angle square root, starting from $0$ and $1$ for the
two endpoint cosines. [The integer calculation](check_holonomy.py)
rounds outwards to multiples of $2^{-256}$ after every operation. It
evaluates both the 768 individual factors and the grouped product.
For a nonnegative endpoint $a/2^{256}$ the lower endpoint of the square
root uses the integer square root of $2^{256}a$. Increase the result by
one for the upper endpoint unless the radicand is a square.

Since $K(1)=1$ and $K(z_j)=K(z_{8-j})$, the vector with entries
$(-1)^j$ has eigenvalue

$$
 -76969115
 < 10^{14}\bigl(1-2K(z_1)+2K(z_2)-2K(z_3)+K(z_4)\bigr)
 < -76969108 .
$$

[The Lean calculation](../formal/overlay/Paper/ReflectionModes.lean)
starts from this grouped mode formula. The two positive or zero
cosines are $\cos((4-j)\pi/16)$ and $\cos((4+j)\pi/16)$ for
$0\le j\le4$. The other two are their negatives. In both charged
colors together the spatial multiplicities are $16,48,48,16$.
[Dyadic intervals](../formal/overlay/Paper/Dyadic.lean) in units
of $2^{-256}$ enclose each positive factor. Sixteen integer Newton
iterations propose square-root bounds. Squaring both endpoints
checks the proposal. [Kernel reduction](../formal/overlay/Paper/ReflectionBounds.lean)
verifies all four ratios and the strict eigenvalue bounds.

For the eight histories the signed quadratic form is eight times
the eigenvalue. Even an entrywise error at most $9/10^8$ leaves it
negative, since

$$
 -8\cdot76969108+10^{14}\cdot64\cdot9/10^8=-39752864<0.
$$

[The matrix proof](../formal/overlay/Paper/ReflectionMatrix.lean)
includes this stability estimate and rescaling by positive slab
weights. The identification with the lattice Pfaffian above and the
gauge integration below are separate written arguments.

For [any even $N\ge4$](reflection-modes.md) one can use a finite list
of rotations about the same axis and real coefficients with a negative
quadratic form. The rest of the proof only uses that strict inequality.

## Integrating the two gaps between the slabs

A prescribed flat history has Haar measure zero. Also, if the spatial
links on each slab are exactly one, gauge averaging loses the relative
color frames. We keep two small noncommuting spatial holonomies until
after the unobserved links have been integrated.

Take the two slices $N/2-1,N/2$ and their reflected partners. Each slab
contains all its spatial links and the time links joining its two slices.
On **both** slices put constant spatial links

$$
 A_0=e^{\mathrm i r\sigma_1},\qquad
 A_1=e^{\mathrm i r\sigma_2},\qquad A_2=1 ,
$$

where $r>0$ is small and $\sigma_1,\sigma_2$ are the first two Pauli
matrices. In history $j$ every time link in the positive slab is $T_j$.
The reflected slab has $T_i^{-1}$ in increasing time. The gaps have lengths $N-2$ and $N$ in fine steps.
All internal plaquettes tend to one as $r\downarrow0$. For small $r$ their weight
in each slab is strictly positive. Write this weight as $w_j$ on
the positive side and $w_i$ on the reflected side.

Every remaining plaquette is confined to one of the two gaps, including
its endpoint spatial links. The prescribed endpoint links are the
same for all $i,j$. Thus the two gap integrals use a **common** gauge
weight. Removing the constant $e^\beta$ per plaquette, let $E$ be the
sum over gap plaquettes of $1-\operatorname{tr}U_p/2=\|1-U_p\|^2/2$
in the doublet operator norm. Denote the product of their cutoff factors
by $W$. Write $dU$ here for Haar probability on the unfixed links.

Take as a trial filling the same $A$ on every slice and identity time
links in the gaps. The temporal plaquettes are one. The nontrivial
spatial plaquettes obey

$$
 \|A_0 A_1 A_0^{-1} A_1^{-1}-1\|
 =\|A_0 A_1-A_1 A_0\|=2\sin^2r .
$$

Taking $C_N=12(2N)^4$ bounds the trial energy by $C_Nr^4$.
By continuity $W>0$ in a neighborhood of the trial field, with
$E<2C_Nr^4$ there. For fixed small $r$, the number
$M_r=\int_{E<2C_Nr^4} W\,dU$ is positive. Hence

$$
 \frac{\int_{E>3C_Nr^4} e^{-\beta E}W\,dU}
      {\int e^{-\beta E}W\,dU}
 \le \frac{\sup W}{M_r}\,e^{-\beta C_Nr^4}.
$$

No fermion factor enters this probability. We now control it on the
complementary set.

## Why only a center sign remains

For $E\le3C_Nr^4$, each temporal plaquette in a gap differs from one
by at most $\sqrt{6C_N}r^2$. Let $q_x$ be the temporal transport through
that gap at a spatial vertex $x$. Write $y=x+\hat k$ for a spatial
neighbor. Telescoping the strip of temporal plaquettes, with unitary
transports to a common base point, gives

$$
 \|q_x A_k-A_k q_y\|\le 2N\sqrt{6C_N}r^2.
$$

Following $2N$ consecutive spatial edges around direction $k$ gives

$$
 \|q_x A_k^{2N}-A_k^{2N}q_x\|
 \le (2N)^2\sqrt{6C_N}r^2 .
$$

For $k=0,1$, the identity part of $A_k^{2N}$ drops out, leaving
$|\sin(2Nr)|$ times the commutator norm with $\sigma_1,\sigma_2$,
respectively. For $0<2Nr<\pi/2$ use $\sin(2Nr)\ge4Nr/\pi$.
Both commutator norms are at most $\pi N\sqrt{6C_N}r$. A limit of $q_x$
commutes with both Pauli matrices and hence is $1$ or $-1$.
The edge estimate and $A_k\to1$ force the same sign at all vertices
in a given gap.

Gauge-transform the interior of each gap to put all its time transport
on the last time step, leaving the endpoints fixed. All intermediate
spatial links then tend to one by the temporal plaquette estimate,
starting from the first slice. In the limit the only additional time
links are constant center signs. They disappear under the adjoint.
By compactness and continuity, uniformly on $E\le3C_Nr^4$, the
Pfaffian tends to the flat value for $T_jT_i^{-1}$ as $r\downarrow0$.
Indeed a sequence violating uniformity would have a subsequence
with both signs fixed in the limit, and hence the asserted flat spectrum.

For fixed $r,\beta$, write $J_{ij}$ for the average of $p(U)$ over the
gaps with weight $e^{-\beta E}W$. The preceding estimates and
$0\le p(U)\le1$ give

$$
 \lim_{r\downarrow0}\limsup_{\beta\to\infty}
 \left|\frac{J_{ij}}{P(1)^3}-K(z_{j-i})\right|=0 .
$$

An entrywise error changes the quadratic form by at most the maximum
error times the square of the sum of absolute coefficients.
Choose $r$ small first, then $\beta$ sufficiently large. The same real vector still gives
a negative quadratic form in $J$. The original density integrated over the gaps at the prescribed
slabs is $w_iw_jJ_{ij}$ times a common strictly positive constant.
Divide the test coefficients by the corresponding $w_j$.

## A polynomial supported strictly inside the positive half

Freeze these $N,r,\beta$. Write $V_j$ for the prescribed positive
slab and $V$ for its variable links. For a positive integer $l$ use
the following polynomial, divided by its integral in product Haar
probability on the slab,

$$
 \prod_{\substack{e\\\text{slab links}}}
 \left(\frac{1+\operatorname{tr}(V_{j,e}^{-1}V_e)/2}{2}\right)^l .
$$

The product with $l=1$ lies in $[0,1]$ and attains one only at $V_j$.
Outside a neighborhood of $V_j$ its maximum is strictly smaller than
its minimum on a sufficiently small ball about $V_j$. The ratio of
the integrals of its powers on these regions therefore tends to zero.
The normalized polynomials concentrate at $V_j$.

Take their linear combination with the coefficients just obtained.
The two slabs use independent Haar variables before weighting.
The density integrated over the gaps is continuous, so the reflected
form of this combination tends to the strictly negative matrix form
divided by the positive vacuum integral. Some finite $l$ suffices.

Finally average the polynomial over gauge transformations at all
vertices of its slab. This preserves its degree bound and its support.
The positive slab and its reflection have disjoint vertex sets.
Their two gauge averages thus extend to independent vertex changes
of variables of the full gauge integral, including the incident gap
links. The Wilson weight, Haar law and oriented Pfaffian are invariant
under each change by [Step 4](../formal/overlay/Paper/Step04.lean). The reflected form is unchanged. This gives the
claimed gauge-invariant polynomial.
