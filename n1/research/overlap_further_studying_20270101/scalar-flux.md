# The cubic supercharge image survives projection by total derivatives

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Assume the massless AP field comparison of
[Three spinors](three-spinors.md), [Square source](square-source.md)
and the axial and supercurrent identities cited below. We work **after**
the two regulator limits, on the physical centered spaces. The estimates
in the normalization level are applied only afterwards.

For a spinor $Y$ of charge one modulo four let
$C(Y)=\sum_\alpha Q_\alpha Y^\alpha$ in the dual basis, and use
$\bar C$ on the reflected spinors. Denote the neutral full scalar
space through six by $H$ and the vector space of neutral
four-vectors through five by $V$. The source space $D_+$ consists of
copies of $(1/2,0)$ through $11/2$ modulo derivatives in the
indicated charge. Let $D_-$ be its reflection. All spaces here
are multiplicity spaces. With $H'=H/\partial\cdot V$,
\[
 \dim H'=7,\qquad
 \operatorname{rank}(C:D_+\to H')=3,\qquad
 \operatorname{rank}\big((C,\bar C):D_+\oplus D_-\to H'\big)=5.       \tag{1}
\]
The only intersection of the two images is the lower line of the
trace of the stress tensor. This is a result on contracted current
insertions. A contracted insertion need not be closed under a
specified single charge.

## 1. Divergences, including the anomalous one

Use $A=F_+,B=F_-,p=\lambda_+,m=\lambda_-$ for the free coordinates
in [Symmetry (6), Theorem 3](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md).
With derivative counts fixed by dimension, the complete list is

| representation | dimension | types with multiplicities |
|---|---:|---|
| vector | 3 | $pm$ |
| scalar | 4 | $AA,BB$ |
| vector | 5 | $AA,BB,pm,pmA,pmB$ |
| scalar | 6 | $AA,BB,pmA,pmB,AAA,BBB,p^4,m^4,2p^2m^2$ |

Here the field equations have already been divided out. For one
direct count each jet of order $h$ adds $(h/2,h/2)$ to the
letter spins. Contract two colors by a dot, three by epsilon.
For a scalar, paired spins must agree. Thus at six the curvature
pair needs one derivative on each, and the mixed gluino pair
with $A$ needs a derivative on $p$, or with $B$ on $m$.
Three curvatures require all equal chiralities, giving the
alternating spin tensor. The vector test permits a difference
of half in both spins and requires the two pair sums to be
half integral. This puts both derivatives of $pm$ at five on
different slots. The spin-zero same-chirality odd pair is a
symmetric color tensor, giving two singlets in the mixed
quartic. The alternating fourth power of the six modes of
one chirality is dual to the alternating second power, giving
one singlet. This proves the count, which persists by the
compact intertwining of Three spinors §1.

The top divergence $V_5/V_3\to H_6/H_4$ has rank **four**.
First, in normalized coordinates the derivatives converge
to their free matrices as in Three spinors. The derivatives
of $AA,BB$ give the two gradients at five. Their divergences
hit the two nonzero gradient squares at six. For example on
two factored complex null momenta the square of their sum is
a nonzero multiple of the product of the two spin brackets
and the curvature contraction is the square of one bracket.
For $pmA$ use the vector
\[
             \epsilon_{abc} A^a_{\alpha\beta}
                             p^{b\beta}m^c_{\dot\alpha}.
\]
In the free divergence only the derivative on $p$ contributes.
Its positive indices are symmetric and contract with $A$,
and its negative index contracts with $m$. This is nonzero
on independent jets of three distinct colors. Reflection
gives the fourth direction. Their types are distinct.

For the reverse bound use the **physical** vector $R$ of
dimension three, in normalized coordinates, rescaled to tend to
the free bilinear. Form
\[
                 K_\mu=\partial^\nu
                  (\partial_\nu R_\mu-\partial_\mu R_\nu).
\]
Its divergence vanishes by commuting derivatives. Its top at
five is nonzero since, after normalizing the derivatives, the
limit is the free Laplacian of $pm$. The free divergence is zero
and the sum of the two null momenta can have nonzero square.
Thus the kernel on the top has dimension at least one. Moreover
its entire line lifts to an exact kernel, so no extra lower
scalar arises from a cancellation among top divergences.

At the lower weight the divergence has rank **one** by
[Axial anomaly (9)](../overlap_adjoint_20261205/overlap_schedule_axial_anomaly_dec27.md).
The two mass descendants $F,\bar F$ there are independent since
their normalized directions tend to the two separate curvature
squares by Symmetry (6). Both coefficients of the divergence are
nonzero. In the quotient their classes span one line, also spanned
by the stress trace by the same formula. In particular the
divergence rank is five through the full cut. This proves
$\dim H'=12-5$ and leaves a six-dimensional top quotient.

## 2. Reading the cubic in this quotient

The charge commutes with translations and respects rotations,
so the contracted maps descend. The source dimensions are three
each by [Spinor quotient (1)](spinor-quotient.md).
At the lower weight $C(Y_0)$ and its reflection are the two
mass descendants up to nonzero factors by Three spinors (2)
and [Algebra (16)–(18)](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md).
This accounts for the common line.

For the rest use the top graded spaces in the normalized
coordinates of [First §2](../overlap_adjoint_20261205/reduced_differential_20261228/First.md)
with the compact intertwiner on all cuts. Write
$D_{\ell,\alpha}$ for the normalized charges there,
$D_{\ell,-}=d_\ell$, and $\mathrm{pr}$ for projection to
the full rotation scalar. Use $\pi$ to pass to the top
through six. This projection $\pi$ discards the two
lower scalars. Give the top a fixed rotation-invariant
metric. Write $P_\ell$ for the orthogonal projection off
the four top divergences in §1. These projectors converge
to the corresponding free projectors $P_\infty$ by the
four independent columns and the exact upper bound.

The contracted column of the lift of $Y_1$ tends at the
top to a nonzero multiple of $AAA$. Indeed the free
variation replaces $p$ by $A$. The other two curvatures
are coupled to spin one by the alternating vector
product, so the remaining contraction is the determinant
of the three spin-one vectors with the alternating color
tensor, with nonzero coefficient. This uses only the
given free limit. The reflected test gives $BBB$.

For the cubic choose the **corrected** preimage $i_\ell x$
of Square source (1) in the coordinates for $q=Q_-$.
Rotate the tensor of the charge component and this preimage
together and average. This is an allowed source in the
invariant tensor space: the charge factor transforms as
a doublet, so only the dual doublet of the preimage
contributes. The resulting source tends to a nonzero
multiple of the invariant $Y_2$ tensor. Indeed the one
derivative of the three negative gluinos has positive
weight $+1/2$, the two negative derivative indices in
the second jet are symmetric, and the input $x$ contracts
the negative spins to zero. It is the weight opposite to
that of $q$. The invariant projection of the corresponding
two opposite basis elements of the doublets is nonzero.

By equivariance, applying the charge after this averaging
gives exactly $\mathrm{pr}\,d_\ell i_\ell x$. In particular
the **whole** measured column satisfies
\[
 \boxed{\quad
 P_\ell\pi\,\mathrm{pr}\, d_\ell i_\ell x
       =\tau_\ell\,P_\ell\pi\,\mathrm{pr}\,i_\ell S^2,\qquad
 P_\ell\pi\,\mathrm{pr}\,i_\ell S^2\longrightarrow P_\infty S^2\ne0 .
 \quad}                                                             \tag{2}
\]
The equality uses $d_\ell i_\ell=i_\ell T_\ell$ **before**
projecting, and the limit uses $i_\ell$ tending to the free
inclusion. The nonzero quartic of type $m^4$ has no free
divergence by §1. A projection of $x$ to a bare cubic
before measuring would not give this argument. In particular
we have no need to bound the error of $i_\ell x-x$ by
$o(|\tau_\ell|)$.

Reflect (2) to obtain the $p^4$ limit in the same coordinates.
The intertwiner can be taken common to reflections by
averaging over the compact spin group extended by reflection,
or one may transport the reflected columns using a change
tending to the free identification. In the latter argument
the change acts on both sides of (2) before the orthogonal
projection. We use the same selected construction for both
charges. The four limits $AAA,BBB,m^4,p^4$ modulo the four
divergences are independent. Since $\tau_\ell$ and its
reflection are eventually nonzero by Square source (2),
this proves (1).

## 3. Conditioning of the physical test

On the two-dimensional top source quotient for $Q$ take
the invariant tensors of $Y_1$ and the averaged $i_\ell x$.
They form a uniformly conditioned basis. To see this, the
two free spinor derivatives in Three spinors (1) are
independent and exhaust the derivative rank at the top by
Spinor quotient (1). Their span therefore converges and the
two complementary source limits are independent modulo it.
For the normalized target columns in §2 divide just the
second by $\tau_\ell$. The resulting matrix converges
to an injection. Thus with constants independent of the
late level the **two singular values** of the top contracted
charge in these metrics are comparable to
\[
                         1,\qquad |\tau_\ell| .                      \tag{3}
\]
In particular the small one tends to zero but exceeds
$M^{-4/100}$ by a factor tending to infinity. The reflected
joint top map has two order-one values and two small values
comparable, in order, to the ordered moduli of the two
coefficients. This argument quotients the field equations,
lower scalars and all total derivatives. It does not identify
$\tau_\ell$ with a definite-index integral or imply any
nonvanishing of the **vacuum** scalar $\xi$. The two mixed
quartics supply a complement in the scalar quotient and
are not classified here as cohomology classes.

[Checks](test_np_scalar_flux.py) count the representations
directly with color and statistics and test the rank and
projection arguments on exact tensors.
