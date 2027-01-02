# Two centered equations before normalization

## A left deletion on the full polynomial

Use the [centered words](frame.md) at $m=0$ and the end force
$E_\nu$ in [the physical link convention](ward.md).
In one simple block set $\sigma=g_0^2/2=l/\beta_{\rm bare}$.
A dot means one component of $\mathcal X_\nu$ on the chosen
link ends. Let $\partial_i$ remove a letter in the original
ordered list with its **left** sign. Write the following as
matrix operations in the original orthonormal coordinate
basis of all $4dV$ letters, summing repeated matrix positions
by that basis and respecting the displayed order. Put
$$
 H_1=(1-D)C^{-1},\qquad B=\dot D C^{-1},\qquad
 K=-X^T C\dot D X/2+\operatorname{Tr}(\dot D)/2,\qquad
 L(Y)=\dot Y-(\dot D X)_j\partial_j Y+
                 B_{jk}\partial_j\partial_kY/2 .
$$
For a word $Y$ with smooth coefficients in the varied directions,
the actual normalized integral satisfies
$$
 \omega((DX)_iY)=\omega((H_1)_{ij}\partial_jY),\qquad
 \omega((E_\nu+\sigma K)Y)=-\sigma\omega(L(Y)).                    \tag{1}
$$
Keep the color component of the dot on $E_\nu$. The first
identity holds even pointwise on the undivided ket. The second
uses the original weight including the differentiated collar.
Use $i$ per slot for the full conversion to field order, so
removing two factors changes the relative sign.

Here is a polynomial proof with no inverse at a zero.
For fixed links let $Z(\eta)$ be the original integral with
source $\eta^T\lambda$, $Q=e^{-\eta^TC^{-1}\eta/2}Z$.
Its coefficients are precisely the $X$ words.
Left integration by parts gives $D\partial_\eta Z=C^{-1}\eta Z$,
where the derivative has been put in column order. Hence
$D\partial_\eta Q=H_1\eta Q$. Taking the coefficient on a
list gives the first identity. To differentiate in the link
use $\lambda'=X-C^{-1}X^\dagger$. The variation of the
ket is $-(\lambda')^TC\dot D\lambda'/2$ on the ket by
differentiating the original Berezin exponent and removing the
fixed contact. Explicitly every coefficient is obtained by
testing the inserted physical pair after the earlier word,
giving the minus from the two extra slots. Anticommuting the
adjoints to the filled bra in $Y\lambda'_j\lambda'_k$ leaves
$$
\begin{aligned}
 &Y(X_jX_k-(C^{-1})_{kj})\\
 &\quad +(C^{-1})_{kh}(Y\overleftarrow\partial_h)X_j
        -(C^{-1})_{jh}(Y\overleftarrow\partial_h)X_k
        +(C^{-1})_{jh}(C^{-1})_{kl}
                 Y\overleftarrow\partial_h\overleftarrow\partial_l.
\end{aligned}
$$
For length $b$ a right deletion is $(-1)^{b-1}$ times a
left deletion. The two right deletions are therefore
$\partial_h\partial_l Y$ in the order written. Both $C\dot D$
and $B$ are skew. Contracting with $-(C\dot D)_{jk}/2$
gives $K Y+L(Y)-\dot Y$. Haar integration now gives (1)
since the incoming adjoint derivative contracts a bracket
with two identical color slots. This proof uses the
[centered contraction rule](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_composite_contacts_dec25.md)
at every rank, also in the presence of independent spectator
blocks and nontrivial relifts.

## Polynomial multipliers and the two contacts

For [the free equation basis](rank.md) take the same
unnormalized compact stencil $P$ for the multiplier, including
one open dual color slot. Write $\nabla^\alpha$ for the
symmetrized centered covariant differences and
$\mathcal A=\nabla^\alpha H_1$. In the force row distribute
the differences into their separate signed transports and
include each such transport in $P$ at the varied force site.
In particular $\dot P$ differentiates that transport.
Let $u$ be the product of $t_{N,i}^{-n_i}h_{N,i}^{-k_i}$
for the stated leading fields on each copy, including the
equation. Put
$$
\begin{aligned}
 R_1&=2u\{(\nabla^\alpha DX)P-\mathcal A_j\partial_jP\},\\
 R_2&=u\{(E_\nu+\sigma K)P+\sigma L(P)\}.
\end{aligned}
$$
Contract the matching color and remaining tensor slots.
Use the common basis of (1) in each deletion. If $|P|$
denotes parity, then $\omega(R_i Y)=\omega(\delta_i Y)$ with
$$
\begin{aligned}
 \delta_1Y &=2u(-1)^{|P|}\mathcal A_jP\partial_jY,\\
 \delta_2Y &=-u\sigma\left(
 P\dot Y-P(\dot D X)_j\partial_jY
 +(-1)^{|P|} B_{jk}(\partial_jP)\partial_kY
 +P B_{jk}\partial_j\partial_kY/2\right).
\end{aligned}                                                       \tag{2}
$$
Indeed in $\partial_j\partial_k(PY)$ the mixed terms are
$(-1)^{|P|}[(\partial_jP)\partial_kY-(\partial_kP)\partial_jY]$.
They add on contraction. The last term allows deletions at
different sites of $Y$ even when it is a product of sources.
Use all centered spin contacts when expanding a physical
spectator, including the original uncentered contacts of
[the retained prescription](block.md).

For summation by parts at the bare level use the centered
difference of the normalized stencil on the profile plus
the stencil on the centered difference of the profile.
The sum is zero by shifting the edges in the two directions,
including both antiperiodic signs. Its spectator variation is
zero. In all rows take profile orders in units $a_N$ and sum
over sites without a volume factor at this stage.
The leading profile jets can use centered differences on
the test. Keep these differences in the exact shift identity.
On the reference one can split (1) by taking the opposite
charge component of the **entire** word. On a return carry
the rank character of [the sector comparison](sectors.md).
No component of (2) is discarded using a zero empty term.

## Size and leading jet

Use [the bare kernel extension](frame.md), choosing the
fixed grouped block length $k_0$ so that
$8d(4k_0+3)^4(97/98)^{k_0}<1/4$ on each simple copy.
One can use a smooth cutoff on the individual entries with
twice the supported bound, flat on a neighborhood of
all supported values, and average the matrix extension over
the frame action with the finite dimensional constants
allowed in choosing $k_0$. Equivalently use the equivariant
Hilbert–Schmidt version there and include its norm factor
in choosing $k_0$. Group before absolute summation.
Each unchanged block has row and column sums below $1/4$.
For $\dot D$ mark the block containing the varied link and sum
the two tails in opposite directions, also for the trace.
At most $J_N+1$ additional derivatives and the direction
weights cost $C_j(1+m)^{C_j}$ on a chain of $m$ blocks
at $j=J_N$. The connected cover is at most $C(1+m/b_N)$
by partitioning the walk into lengths at most $b_N/2$.
Thus all required moments are summable and the omitted
long terms in the finite reading cost $C_j e^{-c b_N}$.
The location of the profile remains at the base stencil.

On the good set the clover and Wilson part of the force cost
$C_j t_N$ with the normalized derivatives. The finite shift in
[the Wilson price](running.md) gives its multiplier
$1+2l\kappa/\beta_{\rm bare}$ and remainder with cost
$C_j g_0^2 t_N^3$ there. For a failed support keep the other
collars and differentiate the marked factor itself under
the Wilson weight. If the marked face is good its collar
has a positive lower bound. Otherwise the Wilson part on that
face pays for the bounded differentiated factor. At the moving
threshold the available loss on a failure is
$e^{-c'_j\beta_{\rm bare}t_N^2}\le e^{-c''_j S_{x_N}^2}$ by
[the startup estimate](step.md), enough for all fixed powers
of $\beta_{\rm bare}$ and $t_N^{-1}$. This uses the moving
cap and retains the original predicates. A bound exponentially
small in $\beta_{\rm bare}$ alone would require a fixed
distance from identity.

Through fixed $\bar w$ each row has bounded pre-ratio initial
norm. Order the finite readings by decreasing constituent
count and then increasing total weight. At fixed count
the leading symbol is $2D(p)=i\slashed p+O(|p|^2)$ for
the spin row. For the Wilson force one chord has second
order $\|d_1 A\|_{\rm kin}^2/2$. The left derivative gives the
two incident orientations, hence the backward difference of
$F_{\mu\nu}$ with the **positive** divergence sign after
the force minus. The two longitudinally adjacent end
derivatives cancel the factor $1/2$ of the force. This
proves the prescribed first jet with our kinetic metric.
The multiplier, exterior signs and profile shifts have the
claimed leading jets by [the clover calculation](marks.md).
Higher differences increase the weight. Each additional
normalized link order costs another $t_N$.

For clarity the potentially lower-count costs at this order
are $h_N^{-2}$ for the internal spin deletion and
$g_0^2/t_N^2$ for the derivative on a clover of $P$. They
are bounded and their leading contributions remove two
constituents. A transport hit, trace, slot replacement or
double deletion costs at most $C g_0^2/t_N$ and the extra
spin pair at most $C g_0^2 h_N^2/t_N$. These are $O(t_N)$
by $g_0^2\le C t_N^2/S_{x_N}^2$, $h_N^2\le S_{x_N}$.
All these estimates use the varied block's factors and
the normalized spectator factors. The relative collar
shift is $O(t_N^2)$. At fixed jet order the chain moments
just used require only fixed derivatives, hence have constants
independent of depth. Thus the prescribed free vector occurs
in the diagonal block, with bounded entries in later blocks
and an $O(\max_i t_{N,i})$ error elsewhere. The bare reading
matrix has the same triangular form with identity diagonal.
Choose a basis of (2) in [the rank calculation](rank.md)
homogeneous in the blocks. After the inverse bare reading
the matrix of these rows has a uniformly positive least
singular value for large $N$. Indeed solve for each block
by its fixed injective leading map in order, then absorb the
bounded number of small error terms. For a mixed central
spectator use its smooth polarized arguments as in
[the factor separation](factors.md) before their Wick pairing.
