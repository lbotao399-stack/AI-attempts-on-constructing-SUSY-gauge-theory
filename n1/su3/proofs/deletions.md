# Two exact rows for the octet with polynomial multipliers

OpenAI Codex, 2027-01-01. Adapt
[the centered identities §§1–2](../../research/overlap_adjoint_20261205/overlap_composite_contacts_dec25.md)
and [the schedule rows §2](../../research/overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md)
to [ward](ward.md), [occupied](occupied.md) and [common](common.md).
All slots in the calculation are ordered operators $X$ at the actual
microscopic level, $m=0$. Denote the normalized integral at side
$d$ and depth $N$ by $\omega$. Use
$g_0^2=6/\beta_{\rm bare}$, $\sigma=g_0^2/2$,
$h=h_N$, $t=t_N$ from orderstep. For field order insert $i$
per slot. Hence a term with a deletion pair has the opposite
relative sign. Use a single conversion on the full word.

## 1. Identities at every rank

Let $\partial_i$ delete an original slot with the sign counted
from the left, a dot denote $\mathcal X_\nu^a$ of ward §1 at a
specified site, and set
\[
 H_1=(1-D)C^{-1},\quad B=\dot D C^{-1},\quad
 K=-X^T C\dot D X/2+\operatorname{Tr}(\dot D)/2,\qquad
 L(Y)=\dot Y-(\dot D X)_l\partial_lY+
                         B_{lm}\partial_l\partial_mY/2.
\]
Both $C\dot D$ and $B$ are skew. The full rules are
\[
 \omega((DX)_iY)=\omega((H_1)_{ij}\partial_jY),\qquad
 \omega((E_\nu^a+\sigma K)Y)=-\sigma\omega(L(Y)).                 \tag{1}
\]
Each formula sums over the whole original basis of $32V$
coordinates. The first holds pointwise as an undivided matrix
element. For the second require smoothness in the varied links
on the gap domain, with bounded coefficients and derivatives
on the support. Borel parameters independent of those links
are permitted.

Indeed with $\lambda'=X-C^{-1}X^\dagger$ the filled and empty
relations for $\Psi_P$ give
$D\lambda'\Psi_P=-C^{-1}X^\dagger\Psi_P$ by the two chiral
rows of $D=P_+P+P_-(1-P)$. Move $DX$ past $Y$ to the right
and its resulting adjoint back, which gives
$(-1)^{|Y|+|Y|-r}=(-1)^r$ at position $r$ on a monomial.
The bra kills any residual adjoint. This proves the first rule.

Differentiating the original exterior polynomial of occupied
(1), with the constant fine contact removed, gives
$\dot\Psi_P=-\lambda'^T C\dot D\lambda'\Psi_P/2$ by the
relative sign of the additional physical pair. This identifies
the ket since all ordered coefficients are tested. To compute
$Y\lambda'_j\lambda'_k$ after the bra, the terms with no
deletion are $Y(X_jX_k-(C^{-1})_{kj})$. The other terms are
\[
 (C^{-1})_{kl}(Y\overleftarrow\partial_l)X_j
 -(C^{-1})_{jl}(Y\overleftarrow\partial_l)X_k+
 (C^{-1})_{jl}(C^{-1})_{km}
                 Y\overleftarrow\partial_l\overleftarrow\partial_m .
\]
Here deletion from the right on a homogeneous word of length
$b$ is $(-1)^{b-1}\partial_l$. Thus two successive right
deletions in the displayed order equal $\partial_l\partial_m$.
Contracting with $-(C\dot D)_{jk}/2$ gives $KY+L(Y)-\dot Y$.
Use the divergence-free transported sum of invariant
derivatives from ward §4. For the incoming transport the
potential extra coefficient is a structure constant with
a repeated index and vanishes. The full weight derivative
is $WE_\nu^a/\sigma$ even at a zero by ward §1. Haar
integration gives (1). No logarithm of a Pfaffian enters.

## 2. The marked rows

For each element of freejets (1) use jets §2, with the
multiplier to the **right** of the equation and the same
sign on the prescribed vector. Let $P$ now denote its
unnormalized stencil with one open octet index. Use $n,k$
for the numbers of curvatures and letters including the
leading equation and let $u=t^{-n}h^{-k}$. Use symmetrized
covariant differences $D_c^\alpha$ on the equation. Denote
$\mathcal A=D_c^\alpha H_1$. In the second row distribute
the difference into its signed transports and absorb each
transport into $P$ at the point of the force. Sum over all
these terms and over the matching octet components. With
the free spin and direction components understood, put
\[
 \begin{split}
 R_1 &= 2u\big((D_c^\alpha DX)P-\mathcal A_j\partial_jP\big),\\
 R_2 &= u\big((E+\sigma K)P+\sigma L(P)\big).
 \end{split}                                                       \tag{2}
\]
In particular $\dot P$ includes the transport just introduced.
On a spectator $Y$ the corresponding variations are
\[
 \begin{split}
 \delta_1Y&=2u(-1)^{|P|}\mathcal A_jP\partial_jY,\\
 \delta_2Y&=-u\sigma\big(P\dot Y-P(\dot D X)_l\partial_lY+
    (-1)^{|P|}B_{lm}(\partial_lP)\partial_mY+
                 P B_{lm}\partial_l\partial_mY/2\big).
 \end{split}                                                       \tag{3}
\]
Indeed in $\partial_l\partial_m(PY)$ the two mixed terms
have opposite signs and opposite index order. They add
on contraction with $B$. This proves
$\omega(R_i Y)=\omega(\delta_iY)$, with both ordered
deletions also across different positions of $Y$.

For the first line of freejets (1) take the centered difference
of the normalized stencil on $f$ plus that stencil on the
centered difference of $f$, summed over sites. It vanishes
identically since opposite boundary signs cancel in the product.
The variation is zero. In all rows take the indicated profile
derivatives in units of $a_N$ and sum without a volume factor.
A derivative can use a centered stencil on the profile or
the actual derivative when only its leading Taylor coefficient
is specified. Use the former in the exact summation identity.

Charge splitting of a row means applying the whole identity
to the opposite-charge component of the spectator by occupied
§1, including every saturated coefficient. In particular one
must also keep residues $3$ modulo six in cubic expressions
until a projection or an actual tensor calculation removes them.

## 3. Bounds at birth

Each row costs a pre-ratio constant $C_{J_N}$ on first
insertion. Here are the locality details. In finite §2 put
$T=1-H^2/49$ and take a fixed $k_0$ so large that
$64(4k_0+3)^4(97/98)^{k_0}<1/4$. Group powers of $T$
in blocks of $k_0$ before taking absolute values. Every block
is supported in a ball of radius $2k_0$ and its entry norm
is at most $(97/98)^{k_0}$ on the support. It has a
smooth bounded extension with twice that bound, by cutting
off the squared matrix norm of the entry (or each scalar
entry) above its allowed value. Use the scalar version
with 32 choices per endpoint. The cutoff is flat on a
neighborhood of the allowed values. The remaining short
power and Wilson factor cost a fixed constant.

Sum paths of $l$ blocks with one end fixed. Each undifferentiated
block costs at most $1/4$ in absolute row or column sum.
For $\dot D$ mark a block at a specified link and sum the
two tails in opposite directions. The marked block has only
a fixed number of possible endpoints. This includes a closed
trace through the mark. Up to $J_N+1$ further normalized
derivatives, the changed blocks, their locations, the direction
weights of orderstep and the possible terminal slots cost
$C_j(1+l)^{C_j}$, $j=J_N$. Here distances are bounded by
$C(1+l)$ also when a path winds. A chain admits a connected
cover of at most $C(1+l/b_N)$ balls by partitioning its walk
into consecutive lengths at most $b_N/2$. Thus the cover
cost fits the exponential summation. With the root at the
row, long terms excluded from readings cost $C_j e^{-c b_N}$
or less. There is no absolute summation over individual Wilson
walks inside a block.

On regular supports the normalized clover and Wilson force
cost $C_jt$ before division by $t$, including their normalized
derivatives. For the force this follows from vanishing on
flat faces and from the direction factors. Near the identity
use running §1 to write
\[
 \log w(U)=\log w(1)-6\kappa(1-\Re\operatorname{tr}U/3)
                  +O(\|\log U\|^4).
\]
The Wilson force gets the multiplier $1+6\kappa/\beta_{\rm bare}$
and the rest costs $C_j g_0^2 t^3$, by Taylor with the same
normalized derivatives. On a failed support differentiate
the weight itself on the one marked face, keeping every
other collar. The differentiated smooth factor is bounded.
In the startup estimate the Wilson penalty is unchanged,
and a failed face has chord at least $t$, giving the
reserve $e^{-c_j S_{y_N}^2}$ after the base comparison.
If the differentiated collar is on a good face its value
there is bounded away from zero. Otherwise the Wilson
penalty on it alone suffices. Powers of $\beta_{\rm bare}$
and $t^{-1}$ fit this reserve by orderstep (1). Keep
the predicates on all chains and all fixed stencils.
There is just one such marked row.

## 4. Leading directions

Read through any fixed $\bar w$ with profile units $a_N$.
Write $b$ for constituent count $n+k$, $w$ for total
weight including profile derivatives. In the order of
decreasing $b$, then increasing $w$, each row has its
prescribed free vector, bounded entries in later blocks
and $O(t)$ elsewhere. The constants here are independent
of $J_N,d$. Indeed the fixed moments of the chain estimate
in §3 only use fixed orders for this reading. The leading
spin symbol is $2D=i\slashed p+O(|p|^2)$. The Wilson
force is the backward face difference averaged on the
two longitudinally adjacent links, by differentiating
$S_W$ with $-1/2$ and using
$-\operatorname{tr}T_aT_b=\delta_{ab}/2$. Its first jet
is $\sum_\mu\partial_\mu F_{\mu\nu}$, with the plus sign.
Differences on the multipliers and the profile have their
specified leading jet by jets §2. Higher derivatives raise
$w$ at fixed $b$, and each extra link differential beyond
the stated curvatures costs a further $t$.

The first internal deletion lowers $b$ by two at cost
$h^{-2}$. A force derivative on a clover in $P$ can
lower $b$ by two at cost $g_0^2/t^2$. A derivative on
a transport costs $g_0^2/t$, as do the trace and
letter replacement, and a double deletion costs at most
that. The cubic costs $g_0^2 h^2/t$. The last three bounds
are $O(t)$ since $g_0^2\le Ct^2/S_{y_N}^2$ and
$h^2\le S_{y_N}$ by delay. The collar multiplier differs
from one by $O(t^2)$. The bare stencil matrix on the same
readings has this triangular form with identity diagonal
by jets §2, with fixed bounds for fixed $\bar w$.

Take any basis of freejets (1) homogeneous in these blocks.
After applying the inverse bare reading matrix its row
coordinates $c_i$ satisfy $|\sum\alpha_i c_i|\ge c|\alpha|$
for a fixed $c>0$ at large $N$. Solve for the coefficients
in successive blocks using the injective diagonal maps,
then absorb the finite accumulated $O(t)|\alpha|$.
This includes both octet trilinears in the full spaces.
No statement on the normalized size of a difference
with vanishing leading vector follows from this bound.
