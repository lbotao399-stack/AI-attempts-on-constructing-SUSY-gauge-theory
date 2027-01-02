# Which Wilson modes are filled?

[Article](main.pdf) · [Step 3 in the supplement](details.tex#L25-L45) · [Auxiliary field](fock.md) · [Kernel checks](verification.md)

**Correction to the article.** In the [second bullet before Step 7](main.tex#L191)
read **positive eigenvalue**. Both calculations fill the positive modes
of the same Hermitian Wilson operator. The [proof for ordered insertions](../formal/overlay/Paper/ConeWord.lean)
now includes the vacuum, its sign and the fixed normalization.
The hard gauge cutoff in the first bullet still differs from the target.

## Trace the sign

At a regular gauge field $U$, let $H_W$ be the Hermitian Wilson
operator with the two-link hops of [November (116.6)–(116.7), p. 929](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=929).
Its scalar shift is $-1$. For an eigenvector $v$ with eigenvalue $h$,
the [gap](regulator.md) excludes $h=0$. Hence the occupied projection
$P$ satisfies

$$
P v=\frac{1+\operatorname{sign}h}{2}v=
\begin{cases}v&h>0,\\0&h<0.\end{cases}
$$

| Follow the initial density | What the expression selects |
|---|---|
| [bareDensity](../formal/overlay/Paper/Flow.lean#L34-L40) | [changeM](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Spire/Elys.lean#L12) at [babyM](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vale/Honor.lean#L24), whose scale parameter is $1$ |
| [coneP and spar](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Dial/Cheek.lean#L38-L39) | The occupied line of [funde](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Tulip/Metro.lean#L8). At $1$ this is the projector of [dome](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Tulip/Cloud.lean#L20) |
| [projector](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Series.lean#L26) | Its spectral multiplier [occ](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Series.lean#L139-L154) tests $0<h$ |
| [lineOp](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Fock/Line.lean#L19) | Projection onto the highest exterior degree of the range of $P$ |
| [positive_modes and fine_occupied](../formal/overlay/Paper/ColorBasis.lean) | The same inequalities and the same kernel after the adjoint change of basis |

The last row rules out an implicit replacement of $H_W$ by $-H_W$.
The evolution $e^{uH_W}$ in Step 5 also selects the positive modes
as $u$ tends to infinity. Its [scalar factor](fock.md#the-exact-finite-time-integral)
depends on $U$.

## The color phase and the boundary signs

In the [Pauli-to-symmetric-square matrix](../formal/overlay/Paper/Link01.lean#L10-L14)
the columns are the three adjoint colors. Direct multiplication gives

$$
\begin{aligned}
\mathrm{basis}&=
\begin{pmatrix}
-1/\sqrt2&\mathrm i/\sqrt2&0\\
0&0&1\\
1/\sqrt2&\mathrm i/\sqrt2&0
\end{pmatrix},
&\det(\mathrm{basis})&=\mathrm i,\\
\mathrm{basis}\,\mathrm{basis}^{T}
&=-\begin{pmatrix}0&0&1\\0&-1&0\\1&0&0\end{pmatrix},
&\det(\mathrm i\,\mathrm{basis})&=1 .
\end{aligned}
$$

The matrix after the minus sign is the constant [adjoint pairing](../formal/edits/YM/CF/Matter/Pair.lean.json).
Multiplication by $\mathrm i$ preserves the unitary similarity of the
link matrices and reverses the sign of the bilinear congruence.
Let $W$ act by $\mathrm i\,\mathrm{basis}$ on each site and spin.
With $C$ the target charge matrix, $J_{\rm spin}=C\gamma_5$ and
$J$ the full pairing in the flow coordinates, the [two identities](../formal/overlay/Paper/OccupiedWord.lean)
are

$$
W J_{\rm spin} W^T=J,\qquad W^T J=J_{\rm spin}W^\dagger .
$$

The second follows by conjugating $W^\dagger J=J_{\rm spin}W^T$,
since both pairings are real. The insertion uses $W^\dagger$.

The [flow seam](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Anti.lean#L67) lies at $c=-1$ on every
coordinate circle of period $N$. The [target seam](../formal/overlay/Paper/Wilson.lean#L80)
lies at $d=\lfloor N/2\rfloor$. For a coordinate $x$, let
$\operatorname{val}$ take the representative in $\{0,\ldots,N-1\}$.
The [sign](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Mir/Border.lean#L13-L30) is $-1$ precisely when

$$
0<\operatorname{val}(x-c)\le \operatorname{val}(d-c).
$$

The product of the four signs at a site gives the diagonal matrix
$S$ on all its spin and color components. Its jump occurs at the two
seams. The [hop and determinant calculation](../formal/overlay/Paper/Seam.lean)
gives, for the massless overlap $D$,

$$
D_d S=S D_c,\qquad S^T=S=S^{-1},\qquad
\det S=1,\qquad S^T C D_c S=C D_d .
$$

Each site sign occurs twelve times in the determinant. An insertion
$O(\lambda)$ changes to $O(S\lambda)$ at seam $c$. The vacuum
alone cannot detect a missed sign.

## Every ordered polynomial

Use the flow basis at seam $c$. Here $P$ is the occupied projection
in that basis and $Q$ projects onto positive spin. Write $L_P$ for
the occupied line projection and $\mathcal P(J)$ for the [pair state
in (116.10)](fock.md#which-pairing). The two unit vectors are

$$
\Psi_P=L_P\mathcal P(J),\qquad
\Omega_Q=L_Q\mathcal P(J)=\operatorname{Pf}(J|_{\operatorname{ran}Q})\,b_{I_+}.
$$

Here $b_{I_+}$ is the ordered wedge of the positive spin slots.
[The phase of the reference vector](../formal/overlay/Paper/OccupiedVacuum.lean)
is part of this equation. In the next calculation $i$ labels a
one-particle coordinate, $a_i^\dagger$ creates it and $a_i$ removes it.
For the raw field column $Y=a+Ja^\dagger$, the canonical anticommutators give

$$
\{Y_i,Y_j\}=J_{ij}+J_{ji}=0,\qquad
\{Y_i,a_j^\dagger\}=\delta_{ij}.
$$

The Kronecker entries use the orthonormal coordinate basis. A polynomial
$A$ therefore has an ordered evaluation $A(Y)$. The right derivative
$\partial_i$ removes a letter with the sign for crossing all letters
to its right. Moving a creator through $A$ gives

$$
(\partial_i A)(Y)=A(Y)a_i^\dagger-a_i^\dagger A(-Y),\qquad
A(Y)Y_i=Y_iA(-Y).
$$

Between $\Omega_Q$ and $\Psi_P$, write $y$ for the common column of
matrix elements in the second equality. Denote the
corresponding columns with $a^\dagger$ and $a$ on the right by
$c_R,t_R$, and those on the left by $c_L,t_L$. The [occupied and empty
slots](../formal/overlay/Paper/RawField.lean) give

$$
\begin{array}{lll}
y=t_R+J c_R,& P^T c_R=0,&(1-P)t_R=0,\\
y=t_L+J c_L,&(1-Q)^T c_L=0,&Q t_L=0 .
\end{array}
$$

Use $PJ=JP^T$, $QJ=JQ^T$ and $J^2=-1$. Thus

$$
(1-P)y=Jc_R,\qquad Qy=Jc_L,\qquad
c_R-c_L=J(P+Q-1)y .
$$

The substitution by $W^\dagger$ takes the last matrix to $CD_c$.
Indeed in the Pauli basis $D_c=\gamma_5(P+Q-1)$ and
$J_{\rm spin}=C\gamma_5$. After the seam substitution the matrix is
$M=CD_d$. For the resulting matrix element $f$, with $\lambda$ the
column of target generators,

$$
f(\partial_i A)=f\big(A(M\lambda)_i\big).
$$

Write $G_M=\exp(\lambda^T M\lambda/2)$. The right product rule gives
$\partial_i(G_{-M}A)=G_{-M}\partial_i A+G_{-M}A(M\lambda)_i$.
Consequently $A\mapsto f(G_{-M}A)$ kills every right derivative.
A word missing slot $i$ is the right derivative of that word followed
by $\lambda_i$. Only the ordered product of all slots, denoted by
$\mathrm{top}$, can survive. Since $G_{-M}\mathrm{top}=\mathrm{top}$,
[uniqueness](../formal/overlay/Paper/SourceRecursion.lean) gives

$$
f(A)=f(\mathrm{top})\,[\mathrm{top}]\big(G_M A\big).
$$

Here $[\mathrm{top}]$ extracts the coefficient in the order of
[the target integral](../formal/overlay/Paper/Target.lean#L17-L28).

## Normalization at a zero

Let $X$ evaluate the transformed top product. Invertibility of the
coordinate change gives $X Y_i=0$ for every $i$. Taking adjoints and
multiplying by $J$ gives $(a-Ja^\dagger)X^\dagger\Omega_Q=0$.
The empty coefficient fixes a solution of these equations. Indeed,
a coefficient on a nonempty set is determined by removing one
of its occupied indices on the left and reading smaller sets on the
right. Thus $X^\dagger\Omega_Q$ is a scalar multiple of $\mathcal P(J)$.
The [unit norm](../formal/overlay/Paper/PfSign.lean) gives

$$
\langle\mathcal P(J),\Psi_P\rangle
=\langle L_P\mathcal P(J),L_P\mathcal P(J)\rangle=1 .
$$

So $f(\mathrm{top})$ is independent of $P$. At $P=Q$ the reference
matrix is $C$ and $f(1)=1$. This fixes
$f(\mathrm{top})\,[\mathrm{top}]G_C=1$ for **every** $P$. Hence

$$
\boxed{
[\mathrm{top}]\big(G_{CD_d}O\big)
=[\mathrm{top}]G_C\,
\langle\Omega_Q,O(S W^\dagger Y)\Psi_P\rangle .}
$$

The final relabeling of all slots acts on the bra, the operator and
the ket together. The [theorem fine_word](../formal/overlay/Paper/ConeWord.lean)
includes this relabeling. In particular, $O=1$ gives the signed
$\operatorname{Pf}(CD_d)/\operatorname{Pf}(C)$ in the matrix element.
A missing positive pair can have vacuum zero and two-letter value
$+1$. An extra occupied negative pair gives $-1$ for its two letters.
[The direct calculation](fock.md#3-read-the-fock-matrix-element)
keeps track of both signs.

## Does the frame average change the state?

The [phase prescription](frames.md) in November §117 makes two
averages. The first integrates the logarithm of a change of frame.
The second averages over lattice symmetries. In the adjoint both
averages vanish.

Indeed the pairing and the projection are independent of the frame.
For slow frames $x,y$, let $F(U,x,y)$ be the logarithm in the
[transition law](../formal/overlay/Paper/FramePhase.lean). The occupied
vector is nonzero. The transition law and the additive cocycle give

$$
e^{F(U,x,y)}=1,\qquad
F(U,x,x)=0,\qquad F(U,x,y)+F(U,y,z)=F(U,x,z).
$$

Along a slow path starting at $x$, the transition from $x$ is
continuous and takes values in $2\pi\mathrm i\mathbb Z$. It stays zero.
The hypothesis **truckV** gives paths from $x$ and $y$ to a common $z$,
with the bound on the paths required by the transition law. Therefore
$F(U,x,y)=0-0=0$. This last argument is needed even though the
exponential is one.

| Source expression | Why it simplifies |
|---|---|
| [song](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Brace/Band.lean#L11-L12) | A frame of nonzero weight is slow. Every integrand is zero. |
| [hum and candle](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Spire/Sum.lean#L15-L45) | Each symmetry preserves the two bounds, so every summand is zero. The imaginary part of the difference is zero. |
| [changeM](../formal/overlay/Paper/ChangeInitial.lean) | The phase is one. At the initial Wilson band $\|\Psi_P\|=1$, so division by its norm leaves $\Psi_P$ unchanged. |

The size condition **roundZ** and the slow paths in **Pearl** enter
[change_word](../formal/overlay/Paper/ChangeInitial.lean). At a later
scale the same argument removes the two explicit phases. It does
not identify the running band with the initial Wilson projection.

## What can be integrated?

Allow the coefficients of $O$ to be bounded measurable functions of
the links, as in [Tame](../formal/overlay/Paper/Tame.lean#L33-L34).
This includes [all ordered products of the target fields](../formal/overlay/Paper/Observables.lean)
at fixed lattice spacing, including coincident sites. There are two
choices of weight.

* The [smooth-weight theorem](../formal/overlay/Paper/ConeWord.lean)
  uses the exact Wilson factor and cutoff of the target.
* The [sharp-weight theorem](../formal/overlay/Paper/BareWord.lean)
  uses the exponential of a continuous real action on the closed
  set where every plaquette satisfies $\|1-U_p\|_{\rm op}\le t$,
  and zero outside it. Here $t>0$ and the frame bounds must hold
  throughout that set.

For the second statement, the eigenvalues of an SU(2) plaquette are
$e^{\mathrm i\theta},e^{-\mathrm i\theta}$. Both singular values of
$1-U_p$ coincide. The [flow chord](../formal/overlay/Paper/HardSet.lean)
therefore satisfies

$$
\frac{\|1-U_p\|_{\rm F}^2}{2}
=2-\operatorname{Re}\operatorname{Tr}U_p
=\|1-U_p\|_{\rm op}^2 .
$$

The subscript $\mathrm F$ denotes the Frobenius norm. A site is
[flagged](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/RG/Masks.lean#L35-L40)
only if it touches a face **strictly above** the repair threshold.
By [Ladder.regular](../formal/overlay/Paper/Flow.lean#L51-L55)
the density threshold is no larger. Thus the flag set is empty,
including at equality. The [repair rule](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Skye/Pine.lean#L56-L62)
leaves every link unchanged for every choice of labels. The two
plaquette bounds on the repaired field apply to the original links.
This avoids halving the threshold, as in the sufficient test
**hard_guard**.

The [Haar measures agree](../formal/overlay/Paper/GaugePrior.lean).
The group isomorphism preserves Haar probability, and each auxiliary
label also has total mass one. Write $w(U)$ for either gauge weight
and $dU$ for the product Haar probability. The equality for the
ordered word, integrated and divided by the integrated vacuum, is

$$
\frac{\int dU\,w(U)\,[\mathrm{top}]\big(G_{CD_d}O\big)}
     {\int dU\,w(U)\,[\mathrm{top}]G_{CD_d}}
=\frac{\int dU\,w(U)\,
 \langle\Omega_Q,O(S W^\dagger Y)\Psi_P\rangle}
     {\int dU\,w(U)\,\langle\Omega_Q,\Psi_P\rangle}.
$$

The common nonzero orientation $[\mathrm{top}]G_C$ cancels. The
vacuum matrix element is nonnegative on the support and strictly
positive near the trivial field. This neighborhood has positive Haar
measure. The [integrability argument](../formal/overlay/Paper/HardWeight.lean)
uses boundedness on the regular set and does not differentiate the
indicator. The [result with the labels](../formal/overlay/Paper/HardRoof.lean)
keeps the entire closed set. The [flat example](flat-modes.md)
forbids division at each fixed field.

The same $w$ occurs on both sides. [Exchange the gauge weights](gauge-weights.md)
by inserting their relative factor in both integrals. The remaining
estimate concerns the resulting centered insertion. A [test involving
all the plaquettes](support.md) explains why its dependence on the
observable matters.
