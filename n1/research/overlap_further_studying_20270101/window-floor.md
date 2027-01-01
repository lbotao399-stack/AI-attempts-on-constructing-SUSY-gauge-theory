# From the measured rows to the Gaussian comparison on a marked lattice

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We verify the second real input of
[Spin Gaussian §2](../overlap_adjoint_20261205/overlap_spin_gaussian_dec25.md)
for the selected row construction, with arbitrary fixed derivative
order, including after restriction to an arbitrary union of read
coordinates. This gives an entrywise majorant for
[the variable-read estimate](adaptive-read.md). The proof uses
a local linear reconstruction and a geometrically convergent
polynomial for every compressed inverse. In particular it
does not require an estimate for an unselected interacting
propagator.

Use the defining gauge data of the
[fixed manuscript, pp. 72–74 and 119–126](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf)
(blob 693327be07b624cd7c98344da10f6c6bab533fbb) as in
[Integration](../overlap_adjoint_20261205/overlap_order_integration_dec26.md).
Here are the inputs to the verification. We keep fixed the
adjacent indices, ratios, real sector geometry and outer choices.
In particular we use the good analytic row charts on every
selected numerical patch, fixed positive direct and noise
coefficients, and the fixed-type absolute exponential path
bounds on the gauge rows $\ell,\ell',M$ of the unmarked
history. On these patches the coarse plaquettes have chords
at most $C_L t$ and every row contributing to the affine
subtractions uses its unclipped good branch. We do not use
an inverse bound or a small Gaussian residual as an input.
The all-scale construction of the unmarked rows and the
energy estimates placing a sector on its indicated patches
are separate issues.

## 1. A local left inverse, including links that cross cell faces

Use the common positive-link coordinates, with the tree
coordinates set to zero in each cell. At a flat field let
$Q$ be the derivative of the actual rooted bond. In additive
coordinates $Q\,du=d'(u|_{\rm roots})$. Indeed the predictor
transforms at its two roots. Apply the gauge transformation
$\exp(-s u)$ to the identity, differentiate at zero, and
use the same orientation on the bond and the gradient.
Equivalently all sampled paths on a gradient telescope and
the two frame displacements leave just the root values.
The rooted branch is analytic here. In a fixed patch the
linear functional has bounded absolute sum at fixed $L$.

For each active link $e$ take a rectangular lift containing
the two trees, the link and, for a crossing, that bond's
predictor stencil. Its size is bounded at fixed type. Form
$u$ by integrating the additive field on the ordered coordinate
paths from a fixed corner of this lift. On the needed patch
\[
                     a-du=B\,da .
\]
The row for a link in $B$ is the signed list of plaquettes
obtained by commuting the appended link across the subsequent
coordinate segments and canceling opposite steps. In particular
each row has bounded length, including at a seam by lifting.
Let $P_e$ denote integration on the route between roots
through the tree, $e$, and the reverse tree. It reads $a_e$.
Let $Q_e$ be the corresponding predictor row, zero for an
internal link. Since the two rows agree on gradients,
\[
                   a_e=Q_e a+(P_e-Q_e)B\,da .                       \tag{1}
\]
This is a reconstruction by actual measurement and direct
curl rows. No period constraint on a harmonic one-form was
imposed. On the lifted patch the rooted gradient identity
can use the restriction of any extension of $u$ across the
rest of the torus, since the full finite query stencil lies
inside the lift.

Compress now to the active input coordinates. Every term
in (1) that depends on these coordinates has its row selected
by the potential-link rule. A missing row has zero restriction
there, including for the predictor, since selection uses the
possible arguments before any evaluation. In a common color
frame use the direct parts of the plaquette rows and the
noise rows with their original signs and positive weights
in (1). For a channel average one may use one fixed
positive-weight channel and undo its weight. All orientation
rotations on the rows and on the active coordinates are
orthogonal.

At the actual gauge field choose a coarse axial gauge for
each such fixed patch and extend it constantly through its
fine cells. By telescoping parallel transports around the
same finite rectangles, the logarithms on this patch and
the copied links are $O_L(t)$. The curvature derivative
and predictor derivative in that frame differ from their
flat values by $O_L(t)$ in absolute row sums, by analyticity
on the fixed patch. Transfer the resulting reconstruction
back to the original colors. These local gauges need not
agree between patches. Their individual changes are
isometries, and in each reconstruction the inputs and
outputs use the **same** gauge within that patch. This is
a pointwise estimate and these gauges are not differentiated.

Write $L_{\rm act}$ for the selected linear map. The rows
of (1) assemble into a map $R$ with bounded absolute row
and column sums, because a fixed site meets boundedly many
of the patches. The same argument gives
\[
       \|R L_{\rm act}-1\|_{\rm row,col}\le C_L t .
\]
Here and below the norm is the larger of the two sums,
maximized over rows or columns. In particular for late
enough delay $\|L_{\rm act}a\|_2\ge\|a\|_2/(2\|R\|_{2\to2})$
on nonempty active space. This proof allows a different
tree in each cell and a different active set on each
history. Inactive coordinates receive the identity completion.

## 2. Entry envelopes on the same chart

For a block $i$ use the distance $d$ between projected
initial sites in coarse units and
$\tau(i)=(1+d(o,i))^P$. Use ordered coarse directions of
size at most $t'\tau$ with $t'\le2t$. Write $G$ for the
completed precision, $j$ for the affine source. For
$0\le h\le R_0$ the following bounds hold, with $R_0$
any fixed number of derivatives and either endpoint for
the weight on a matrix:
\[
 \begin{split}
  c\,1&\le G\le C\,1,\\
  |\partial^hG_{ij'}|&\le C\tau(i)^h t^{[h>0]} e^{-c d(i,j')},\\
  |\partial^h j_i|&\le Ct\tau(i)^h .                              \tag{2}
 \end{split}
\]
Constants here can depend on the fixed type, $R_0,P$.

Indeed the local maps already used in (1) have bounded jets
in actual link units. On the compact good branch the predictor
uses a fixed finite set of analytic functions near identity.
This also follows directly on the frame slice. The quadratic
form at the identity for the frame minimum is a positive
sum of squared site differences on the patch, strictly
positive with the root fixed. The analytic implicit function
theorem gives its germ. Recentring has invertible linear
part on the constant displacement. The group mean near
identity has the same property on the group tangent.
Each positive derivative therefore supplies at least one
$t$ after normalizing. For a transporter of length $l$
an ordered list of $h$ derivatives has at most $(1+l)^h$
choices up to fixed-type constants. The undifferentiated
factors are isometries. Moving all direction weights to
an endpoint costs at most $(1+C_L l)^{Ph}$, using
$1+d(o,j')\le(1+d(o,i))(1+d(i,j'))$. The stated path
bounds absorb these polynomials at a smaller positive
rate. The channel reversal and color changes obey the
same estimates.

In the affine vector the copied curl and bond discrepancy
are $O_L(t)$ already in value, by the patch gauge. The
unclipped coarse vector is a local curvature and its
$\ell'$ row, hence has this same bound, preserved by $M$.
At a frozen argument use the chart logarithm times its
smooth cutoff at radius $C_L t$. Its value is at most
$C_L t$ globally. Its unscaled derivative of order $h$
costs $C_{L,h}t^{1-h}$ by dilation on the chart with
compact margin. Keeping the frozen group value fixed gives
the claimed normalized bound after multiplying by the
direction factors. Thus the affine vector and all its
normalized derivatives cost $Ct$ with their direction
weights. Forming the selected Gram and its affine source
by matrix multiplication gives (2), including the operator
upper bound by row and column summation. Selection, the
identity completion and all hard decisions are held fixed.

## 3. Simultaneous decay for all principal sets

For any principal set $O$ and $u\ge0$ put $R_O=(G[O,O]+u)^{-1}$.
The compression uses **all** measurement rows acting on
columns in $O$, with zero extension of the input off $O$.
Thus the two spectral bounds in (2) hold verbatim. For a
fixed $\lambda>C$ expand
\[
 R_O=\frac1{\lambda+u}
      \sum_{n\ge0}\left(\frac{\lambda\,1-G[O,O]}{\lambda+u}\right)^n.
\]
Each power is bounded in operator norm by $(1-c/\lambda)^n$.
In exponential row and column norm of some rate $a>0$
the corresponding bound is $K^n$ with $K\ge1$ independent
of $O,u$, by (2) and the bounded fourth-power grid growth.
For each entry interpolate the smaller of these bounds,
the second multiplied by $e^{-a d(i,j')}$, by a geometric
mean. Give the second bound an exponent $\theta>0$ small
enough that $(1-c/\lambda)^{1-\theta}K^\theta<1$.
Sum the geometric series. This gives the entrywise bound
$C e^{-a\theta d(i,j')}/(1+u)$ uniformly over all sets,
including the full coordinate set. In particular the
entrywise supremum over the sets containing an entry
has the same decay.

For a nonempty ordered derivative list $I$ the inverse
differentiation formula is the sum over ordered partitions
$I_1,\ldots,I_b$ into nonempty sublists in their original
internal order, with terms
\[
          (-1)^b R_O(\partial^{I_1}G_O)R_O\cdots
                              (\partial^{I_b}G_O)R_O .
\]
This follows by adding a derivative either to a sublist
or as a singleton at a resolvent. No commuting derivative
hypothesis is needed. Move the direction weights to either
endpoint as above. All intermediate sums have a common
envelope after spending a fraction of the rate, since
there are at most $2R_0+1$ factors. The resulting entry
bound for $h=|I|>0$ is
\[
              C t\tau(i)^h e^{-c'd(i,j')}/(1+u)^2 .                 \tag{3}
\]

## 4. Individual inverse columns, the transpose and their error

Let $O_i$ be the physical midpoint window of radius $r/20$
in coarse units with every color, where $r=b(x)$.
The bounded shifts from projected initial sites imply
$d(k,i)\ge r/25$ for $k$ outside at late delay, by the
torus triangle inequality. Form $T_u$ with column $i$
the zero extension of $R_{O_i} e_i$. Define
$E_u=(G+u)T_u-1$. Inside $O_i$ that error column is zero
for every derivative, and outside it is a sum of products
of $G_{kj'}$ with $(R_{O_i})_{j'i}$. Spend a fraction
of their combined rate on the distance $r/25$. Thus
\[
  |(\partial^h E_u)_{ki}|
      \le C\tau(i)^h t^{[h>0]}
             e^{-\epsilon(r+d(k,i))}/(1+u).                        \tag{4}
\]
Again one may use the other endpoint. This conclusion
does not require $T_u$ to be symmetric, and derivatives
of a window edge do not enter.

Write $R_*=(G+u)^{-1}$ on the whole list. The identity
$T_u-R_*=R_* E_u$ gives the same estimate (4) for
$T_u-R_*$ with an extra divisor $1+u$. Use
\[
      C_{\rm win}=(T_0+T_0^*)/2,\quad \bar a=-T_0^*j,\qquad
      E=G C_{\rm win}-1,\quad w=G\bar a+j .
\]
The symmetric difference from $G^{-1}$ therefore has
exponentially small operator norm, so $C_{\rm win}$
has a uniform floor and upper bound, also on every
principal compression. Its positive derivatives obey
(3) at $u=0$ with a smaller rate. Use the exact identities
\[
 E=G(C_{\rm win}-G^{-1}),\qquad
 w=-G(T_0^*-G^{-1})j .
\]
Then $E$ has (4) at $u=0$ and
$|\partial^h w_i|\le Ct\tau(i)^h e^{-\epsilon' r}$,
while $|\partial^h\bar a_i|\le Ct\tau(i)^h$.
These are precisely the endpoint inputs of
[the ratio estimate §3](adaptive-read.md), retaining
the physical transpose in the mean. The same principal
inverse proof applies to $C_{\rm win}[I,I]$ in the
held marginal with its own bounds, on arbitrary read
sets. Taking the corresponding block of the inverse of
$C_{\rm win}$ would generally give the wrong result.

For the unscaled determinant the difference of diagonal
logs at a site is the integral of the diagonal of
$T_u-R_*$, by integrating scalar resolvents in a spectral
basis. Here the order of the difference is full logarithm
minus individual window logarithm. Thus its value and its
positive derivatives have the corresponding exponential
gain. If the ordered records are required use
$R_*=T_u(1+E_u)^{-1}$. In the difference expand the terms
with at least one $E_u$. For each such factor the positive
row and column bound after removing the direction weights
is $C e^{-\epsilon''r}/(1+u)$. Retain also the leading
$1/(1+u)$ from $T_u$. The ordered products and their
fixed derivatives are absolutely summable before $u$
integration. A fixed charge per visited window and a
polynomial in the number of steps are absorbed by delay,
using the exponential per error. To charge a visit within
$O_L(r)$ of a specified root, sum over that position using
the row estimate to its right and column estimate to its
left. This costs a polynomial in $1+r$ and the number
of positions. Positive and negative tests on a visited
window are retained. This last argument is for the
tail; the local window log without an error factor still
needs its own stationary subtraction.

All real estimates hold independently of the occupied
rank. They concern the gauge Gaussian used for the
physical marked integration. They do not infer the
nonlinear seed energy, the remote reconstruction, or
the all-history pressure bound from a local spectral gap.
