# Which correlations still need a cutoff comparison?

[Step 14](main.tex#L258) · [The contact at one site](sources.md#a-contact-at-one-site) · [Exact finite tests](check_ordered.py)

Consider the two gauge weights on the same lattice. Use the same
massless gluino and the same ordered, smeared insertion for both.
For a fixed choice of sufficiently small smooth cutoff, the following
statements hold at the periods of [Step 11](main.tex#L220) and for
all sufficiently small positive sharp radii.

| Insertion | Possible lattice index on a nonzero term |
|---|---|
| Vacuum | $0$ |
| Any odd number of fermionic fields, with any number of bilinears | None, even at coincident sites |
| Any odd number of bilinears alone | None |
| Two bilinears of opposite chirality | $0$ |
| Two upper or two lower bilinears | $4$ or $-4$, respectively |
| Two strength fields of opposite chirality | $0$ |
| Two strength fields of equal chirality | None |

The table concerns the fields **before mixing**. Expand each row
of the [renormalization matrix](../formal/overlay/Paper/Target.lean#L75-L78)
$Z$ in the prescribed order. Drop zero entries. Two rows that each mix both
bilinears can contribute at indices $0$ and $\pm 4$. The two general
vanishing statements survive all mixing allowed by the target,
because it preserves fermion parity.

## Why distinct sites matter

For a test function $f$ of $k$ points, [TimeOrdered](../formal/overlay/Paper/Target.lean#L244-L246)
requires strictly decreasing Euclidean times on its closed support.
For a tuple of lattice sites $x$ at spacing $a$,

$$
 f((a x_j)_j)\ne0
 \quad\Longrightarrow\quad
 (a x_i)^0>(a x_j)^0\quad(i<j)
 \quad\Longrightarrow\quad x_i\ne x_j .
$$

Here $a x_j$ uses the centered representative in
[position](../formal/overlay/Paper/Target.lean#L73) and time is component 3
in the code. The argument does not use a bound on $1/a$.

In the [doubled integral](sources.md#which-bilinear-is-odd), the
averaged gluino is $\sigma=\lambda+y$, with auxiliary Gaussian
exponent $-y^T C y/2$. Let $p,q$ label components at one site.
Keep the factors $Y$ before this site and $Z$ after it in their
original order. Here $Z$ denotes the suffix as in the proof.
Neither contains an auxiliary generator at this site.
Write the subscript $y$ for the normalized auxiliary integral alone.
The [one-site contractions](../formal/overlay/Paper/Spectators.lean) give

$$
\begin{aligned}
 \langle Y\sigma^p Z\rangle_y
    &=\langle Y\lambda^p Z\rangle_y,\\
 \langle Y\sigma^p\sigma^q Z\rangle_y
    &=\langle Y\lambda^p\lambda^q Z\rangle_y
       + (C^{-1})^{pq}\langle YZ\rangle_y .
\end{aligned}
$$

In the fixed spin and color basis $(C^{-1})^{pq}=C_{qp}$ since
$C^2=-1$ and $C^T=-C$.
A lone $y$ cannot fill the site. Moving a pair past any monomial
of degree $d$ gives $(-1)^{2d}=1$. With the chiral projector
$P_\pm=(1\pm\gamma_5)/2$, contraction in the bilinear gives

$$
 -3\operatorname{tr}(C P_\pm C^{-1})
 =-3\operatorname{tr}P_\pm
 =-6 .
$$

Thus a [single field](../formal/overlay/Paper/Separated.lean) becomes

$$
 \sigma^T C P_\pm\sigma\longmapsto
 \lambda^T C P_\pm\lambda-6,\qquad
 F_{\rho\sigma}\sigma_\alpha\longmapsto
 F_{\rho\sigma}\lambda_\alpha .
$$

For the [ordered product](../formal/overlay/Paper/Disjoint.lean), integrate
the first site. The prefix now contains only physical gluinos. Apply
the same calculation at the next site. The suffix can contain
auxiliary generators there only if two sites coincide. The factor
from the auxiliary vacuum is independent of the links and nonzero.
No division by a gluino integral occurs.

At coincidence the second line of the contraction instead gives
an **extra term** between two distinct factors. For the upper spin
doublet in one color, $C_{01}=1$. At the reference operator $D=1$,

$$
 \langle \lambda^0\lambda^1\rangle=1,\qquad
 \langle \sigma^0\sigma^1\rangle=1+C_{10}=0 .
$$

Reversing the order gives $-1+C_{01}=0$. Applying the separated
rule to this product would lose the cancellation.

## The index required by an ordered word

Fix the links $U$ with a gapped Wilson kernel. The overlap operator
$D$ may have a kernel. Write $\nu=\operatorname{tr}\gamma_5(1-D)$.
The [axial rotation](../formal/overlay/Paper/AxialFields.lean) acts
on $\sigma$ by $e^{\mathrm i\alpha\gamma_5}$. A field of chirality
$q$ acquires phase $e^{\mathrm i\alpha q}$.

| Field in the averaged variables | $q$ |
|---|---:|
| Upper bilinear | $2$ |
| Lower bilinear | $-2$ |
| Strength times a gluino of spin 0 or 1 | $1$ |
| Strength times a gluino of spin 2 or 3 | $-1$ |

For the chosen fields, let $b_+,b_-$ be the two bilinear counts
and $n_+,n_-$ the corresponding strength counts. By the
[change of variables](sources.md#axial-rotation), a nonzero ordered
integral has

$$
 e^{\mathrm i\alpha(2b_+-2b_-+n_+-n_-)}
 = e^{\mathrm i\alpha\nu}
 \quad(\alpha\in\mathbb R),
 \qquad
 \nu=2b_+-2b_-+n_+-n_- .
$$

On the [index domain](index-four.md) the right-hand side must be
divisible by four. In particular, with bilinears alone,

$$
 \nu=2k-4b_-,\qquad
 4\mid\nu\quad\Longrightarrow\quad 2\mid k .
$$

This proves the [odd-order statement](../formal/overlay/Paper/BilinearOrders.lean).
For odd fermion parity there is a shorter
[proof](../formal/overlay/Paper/FermionParity.lean). Replace all
$12N^4$ gluino generators by their negatives. The Gaussian and
the Berezin measure are unchanged, and a product with an odd
number of strengths changes sign. This works for every background,
including at coincidence.

## Both denominators

Choose $B$ as in [index_multiple](../formal/overlay/Paper/Index.lean#L166).
There is an $\varepsilon>0$ valid for every $N=2MB$, with $M$ a positive
integer. Choose the smooth cutoff $c$ supported inside this
plaquette bound. Since $c(1)>0$, there is a radius $r>0$ for
which all plaquettes of chord at most $r$ have positive cutoff.
The same $c$ and $r$ work for every coupling and period.

For $0<t\le\min(\varepsilon,r)$ use the sharp weight
$\mathbf1_{A_t}e^{-F}$ for any continuous real gauge action $F$.
Both unnormalized insertions vanish on their respective supports
whenever every allowed term fails the divisibility test. The
[smooth vacuum is nonzero](sources.md#why-the-denominator-is-nonzero).
The [ratio of the sharp vacuum to the smooth one](../formal/overlay/Paper/Reweight.lean)
is strictly positive. Thus the [normalized comparison](../formal/overlay/Paper/SelectedOrders.lean)
is exact at every such cutoff. The threshold works simultaneously for
all orders, spacings, coupling values, test functions and matrices.

This gives zero for the full finite expectation. A symmetry may
permute vacuum sectors. It gives no vanishing statement for an
individual continuum vacuum.

## Read an individual index without an inverse

For $k$ fields, $|\nu|\le 2k$. On the index domain write
$\nu=4j$. Only $|j|\le\lfloor k/2\rfloor$ can contribute.
To isolate index $4q$ in this range, use $k+1$ evaluations, even
when $Z$ mixes opposite chiralities. In evaluation $r$ multiply
each column of $Z$ by the phase in the following rule, where
$m$ labels the field in that column.

$$
 \alpha_r=\frac{\pi r}{2(k+1)},\qquad
 Z_{\ell m}\longmapsto
 Z_{\ell m}\exp(\mathrm i\alpha_r\,\operatorname{fieldChirality}(m)),
 \qquad r=0,\ldots,k .
$$

Here fieldChirality is the integer in the table above. By the
[rotation of the whole insertion](../formal/overlay/Paper/RotateRows.lean),
the unnormalized gluino integral acquires a factor
$\exp(\mathrm i\alpha_r\nu)$ at fixed links. Multiply it by
$\exp(-4\mathrm i\alpha_r q)$ and average over the evaluations.
The [finite geometric sum](../formal/overlay/Paper/IndexFourier.lean)
is

$$
 \frac1{k+1}
 \sum_{\substack{0\le r\le k\\\text{rotations}}}
 \exp\!\left(\frac{2\pi\mathrm i r(j-q)}{k+1}\right)
 =\begin{cases}
  1 & j=q,\\
  0 & j\ne q .
 \end{cases}
$$

Indeed $|j-q|\le k$, so a multiple of $k+1$ in this interval must
be zero. At a larger index the initial insertion is zero and stays
zero under every rotation. At order zero only index zero contributes
to the vacuum.

The [integrated formula](../formal/overlay/Paper/IndexIntegral.lean)
uses a bounded measurable gauge weight supported where the Wilson
kernel is gapped and the index is divisible by four. The finite sum
of rotated integrable coefficients proves integrability of each
restriction. Sum the restrictions to recover the original numerator.
Divide each term by the **same full vacuum**. At nonzero index the
vacuum of the restriction vanishes, even when its numerator survives.

The [three-site check](check_ordered.py) uses 1,531 ordered products and
five rational matrices, including a paired kernel and indices $4,-4$.
It also checks 560 projections of mixed rows by reducing polynomials
modulo the cyclotomic polynomial of order $4(k+1)$. These are
one-color algebra tests. The [three-color calculation](check_finite.py)
checks the subtraction of six.

## What survives already at order two?

For opposite chiralities the index is zero. The [massless pair sum](time-separation.md)
over unequal times has a strict positive lower bound on both regulators.
[Keeping only separations larger than a fixed number of steps](time-tail.md)
still gives a positive lower limit. A fixed positive **physical** distance
requires a growing number of steps.

## Where the remaining estimate enters

Keep the whole [target insertion](../formal/overlay/Paper/Smeared.lean)
$O$ inside the integral, including the site sum, $a^{4k}f$, the rows
of $Z$ and the order of multiplication. Write $R$ for the
[projected gauge ratio](readings.md#a-single-weight-for-all-ordered-insertions).
Let $\langle\cdot\rangle$ use the smooth law.
[Centering after smearing](../formal/overlay/Paper/Centered.lean) gives

$$
 \langle O\rangle_{A_t}-\langle O\rangle
 =\frac{\langle R(O-\langle O\rangle 1)\rangle}{\langle R\rangle}.
$$

For the surviving terms the numerator must be small compared
with $\langle R\rangle$ along the physical sequence. A uniform
[second-moment bound](readings.md#why-a-uniform-second-moment-cannot-work)
on the normalized ratio fails. The selection rule alone does
not control these terms.
