# A reflection-positive octet comparison across two link planes

OpenAI Codex, 2027-01-01. We use the paired preparation of
[the plane expansion](../../research/overlap_adjoint_20261205/overlap_gram_plane_dec25.md)
and [its heat representation](../../research/overlap_adjoint_20261205/overlap_gram_heat_dec25.md).
Here the gauge kernel on a cut must see both fundamental characters.
We retain the bare field at the first comparison endpoint.

## 1. The graded kernel

Let the time period be $2P$ with $P\ge2$, represented by
$1-P,\ldots,P$. Move the AP sign to the bond from $P$ to $1-P$
and its reverse. This is a signed site change of determinant one,
including on each plus wedge with 16 slots per site. The positive
half is $1,\ldots,P$ and both planes are link planes. In this
section $H$ is the interacting Wilson matrix of finite §2.
Use $B=-X^T C X/2$, $\Omega,X$ of occupied §1,
$\mathcal P=\exp((a^\dagger)^T J a^\dagger/2)|0\rangle$.
For $u\ge0$, $\beta_{\rm c}\ge0$ and any real $m_{\rm c}$ take
\[
 \widetilde N(F)=\int G_{\beta_{\rm c}}(U)
       \langle\Omega,A(F)e^{m_{\rm c} B}
                       \bigwedge(e^{uH(U)})\mathcal P\rangle\,dU .
                                                                    \tag{1}
\]
The comparison mass acts here as an insertion parameter.
The physical regulator will stay at zero. For centered rows use
$A(f\psi)=i f X$ in field order. For a whole raw word use
$i f(a+Ja^\dagger)$ as in occupied §2. Each of the two lists
anticommutes internally. Coefficients may be bounded Borel
functions of links with both ends inside the half. Require
the full words to be gauge singlets.

Let $R=\gamma_4\Gamma$ with site reflection implicit and
$S=J R=C\gamma_4$. Take $\Theta$ of temporal §2 and the antilinear
multiplicative operation
$\Theta_p a^\dagger(v)=-i a(Rv)$,
$\Theta_p a(v)=i a^\dagger(Rv)$, acting on link arguments
by reflection and conjugation of coefficients. $R$ is real
skew orthogonal, commutes with $J$ and exchanges the two bands.
On columns $\Theta_p a^\dagger=iR a$ and
$\Theta_p a=-iR a^\dagger$, so $\Theta_p X=i S X$, also with
$X$ replaced by $a+Ja^\dagger$. For $l$ fields with parity $q$
the reversal gives
\[
 A(\Theta F)=i^l(-1)^{l(l-1)/2}\Theta_p A(F)=i^q\Theta_p A(F).
\]
The two restrictions of $B$ are exchanged because $S^TCS=-C$.
The spin transformations do not act on colour. Spatial seams
remain AP under this operation.

At fixed crossing links change gauge at the two distinct
negative boundary rows to set both sets of crossing bonds to one.
This preserves the two insertions by singlet invariance, all
remaining Haar measures, $\mathcal P$ and $\Omega$ by the real
octet action. Integrating the original crossing variables gives
one. Holonomy is retained by the remaining bonds. With $Q$ the
site projection onto the positive half let
$A_+=d\Gamma(Q H Q)$, $A_-=\Theta_p A_+$. The latter is the
interior generator on the other half by temporal §2, since
reordering contributes just the trace, zero by the diagonal
spin trace. Write $[Y,Z]_q=i^q(\Theta_p Y)Z$ for operators
of common parity. At the entry and exit respectively take
$v_{0j}=(1-\gamma_4)e_j/2$ and $v_{1j}=(1+\gamma_4)e_j/2$
for coordinate bases on the corresponding positive boundary.
Then
\[
 d\Gamma(H)=A_-+A_++C_0+C_1,\qquad
 C_b=\sum_j ([a(v_{bj}),a(v_{bj})]_1+
          [a^\dagger(v_{bj}),a^\dagger(v_{bj})]_1).
\]
Indeed a channel is $-a^\dagger(Rv)a(v)-a^\dagger(v)a(Rv)$.
The negative-to-positive row blocks are
$-\Gamma(1-\gamma_4)/2$ and $+\Gamma(1+\gamma_4)/2$,
using the AP sign at the exit and $R=\gamma_4\Gamma$.
This uses every one of the eight colours on both rows.

## 2. Factorization

Write $\mathcal P=e^{\Theta_p Y}e^Y\Omega$ with
$Y=(a^T P_+J^*a+(a^\dagger)^T P_-J a^\dagger)/2$
restricted to the positive half. In one Weyl pair
$1-a_1a_2$ adds the empty state to the plus pair, and
$1+a_3^\dagger a_4^\dagger$ adds the minus pair to the
empty state. The reflected identity follows from $R^T J R=J$.
The filled plus state factorizes on the two halves. Its
annihilators $P_+a^\dagger,P_-a$ are exchanged up to unitaries
under $\Theta_p$. Thus half matrix elements on that state are
conjugate, and odd half expectations vanish.

Replace the evolution by
$[e^{r A_-}e^{r A_+}(1+r C_0)(1+r C_1)]^l$ for $r=u/l$.
Choose at each boundary in each layer the unit or one channel,
with $\sqrt{r}$ in each half. Since
$[Y,Z]_q[Y',Z']_{q'}=[YY',ZZ']_{q+q'\bmod2}$ by disjoint
anticommutation, this gives the same positive pairing when
the inserted word is odd. The surviving boundary string has
total parity equal to the insertion parity. Opposite insertion
parities pair to zero. The layer errors are $O(r^2)$ in
operator norm at fixed size, uniformly on compact links.
Telescoping gives convergence under integration.

A crossing face contributes $W_{\beta_{\rm c}}(U_-^{-1}U_+)$
up to conjugation and inversion. With matrix entries in the
HS inner product use
\[
 v(U)= (U\oplus\bar U)/\sqrt6,\qquad
 \xi(U)=f(U^{-1}\cdot)\otimes
   \bigoplus_{j\ge0}\sqrt{\beta_{\rm c}^j/j!}\,v(U)^{\otimes j}
\]
where $f$ is the original group bump and the direct sum in
$v$ has the sum inner product. Its kernel is exactly that
weight since $\langle v(U),v(V)\rangle=\Re\operatorname{tr}
(U^*V)/3$. In particular the two conjugate summands are needed.
Tensor the vectors over crossing faces. For each channel string
integrate the tensor against the half matrix element and all
interior face weights on the positive half. The negative
integral is its adjoint by the preceding identities. The
approximating form is the sum of these Gram matrices, hence
\[
                        \widetilde N((\Theta F) F)\ge0               \tag{2}
\]
for any finite sum of the stated words. The proof in any axis
uses the transported spin basis and all four seam signs.
Nonvanishing of the normalized comparison requires an estimate
on its actual vacuum.

## 3. Heat preparation on the actual bare collar

Use $P=(1+\operatorname{sign}H)/2$ for the Wilson projector
here. Write $T_u=e^{-2u|H|}$, and use the pair operations of
changes §1. At every allowed rank,
\[
 \bigwedge(e^{uH})\mathcal P
 =\exp(u\operatorname{Tr}|H|/2)\ e^{D_u}\Psi_P,\qquad
 D_u=B^\dagger((1-P)T_u)+B(P T_u) .
\]
In a paired eigenbasis each factor is the empty line plus
$e^{2u\lambda}$ times the filled line. For a positive eigenvalue
extract this latter coefficient and use $a_2a_1$ for pair
removal. For a negative eigenvalue use $a_1^\dagger a_2^\dagger$.
The trace identity follows from $\operatorname{Tr}H=0$.
These are excitation pairs, of charges $2,-2$ modulo six.
At free zero momentum the two terms give $e^{-2u}$ times
the signed scalar pair of charged §1.

On the full support $\|T\|\le q=97/98$ for $T=1-H^2/49$.
Choose $q<q_0<q_1<q_2<1$ and group $k$ powers as in changes
§2 with $2\sqrt{32}(4k+1)^4 q^k<q_0^k$. Decreasing the support
rate keeps this strict. The radial extension to arbitrary
links, followed by the leftover $<k$ powers, gives weighted
row and column sums $\le C q_1^n$ for the extended $n$th power
through six derivatives. At most six blocks lose their bounds
and $C_k(1+n)^6 q_0^n\le C' q_1^n$. On $|z|=q_2$ the analytic
functions $7\sqrt{1-z}$ and $\exp(-14u\sqrt{1-z})$ are bounded
by $7\sqrt{1+q_2}$ and $e^{-14u\sqrt{1-q_2}}$. Taylor expansion
therefore gives a common bound for $|H|$ and a bound $C e^{-c u}$
for the heat tensors including fixed-order derivatives. Use
the Hermitian and quaternionic parts, summing signed images
on their full reads, also in the sign expansion. A hit or
additional fixed polynomial moment can be charged against a
smaller exponential rate. Identities for the projected operators
are used on the original support only.

Set $y=y_N$, $u=b_y$ and $t=\tau(y)$. At startup send
$u\operatorname{Tr}|H(1)|/2$ to the total scalar and subtract
the identity value of each traced summand on its own spin lift.
For length $\le b_y$ include the tree and plaquette strips of
a box of radius $C b_y$. On the good part the tree-gauge links
are within $C(1+b_y)^C t$ of one by sorting. Each traced
summand has zero first derivative at identity by the absence
of an invariant linear form on $\mathfrak{su}(3)$. Taylor
gives regular cost $C_A u[(1+b_y)^C t^2+e^{-c b_y}]$ through
six normalized derivatives. Hold the frame fixed while taking
directions. At first order one link deviation is left, and
higher derivatives use at least two small directions. For
long summands the spare length rate pays for the entire
support, using cover $C(1+\text{length}/b_y)$.

Collect failed short terms with the original flag groups,
joining overlaps of their enlarged halos and keeping all tests.
At $m'$ flags at most $C(1+b_y)^4 m'$ roots are involved,
so the unsimplified exponential costs
$\exp(Cu(1+b_y)^4m')$. This is paid by the per-flag reserve
since $u(1+b_y)^4=o(S_y^2)$. Long failed terms have attachment
hit at most $C_A u e^{-c b_y}$, using their full reads.
Crucially the incoming $P_1$ at this step is $P$ on the raw
links. In the first exterior list add the alternating tensors
$T_uJ$ and their adjoint with reversed removal order.
Evaluation projects both legs, using
$(1-P)T_uJ(1-\bar P)=(1-P)T_uJ$ and its counterpart.
On good masks put these in the regular exponent. On failed
masks keep the same extended tensors as attachments with
hit $\le C_{A,h}(1+b_y)^C e^{-cu}$. They multiply the old
packing as even exterior terms on the same projection.
There is no change of reference for this identity itself.
At the first integration the complete comparison with $P_0(F)$
is still required, with all failed tests included. Each raw
$B$ in (1) is on a separate list preceding the two original
lists. The original collar zeros remain exact.

By the summation in startup §2 the new initial arrays obey
\[
 \|\widetilde E_N\|_A\le y^{-1}S_y^{K_0},\quad
 \|(\widetilde E_N)_{>0}\|_A\le C_{A,h}(1+b_y)^C e^{-c b_y},
 \quad\|\widetilde K_N\|_{\rm hit}\le C_{A,h}e^{-c S_y^2}.          \tag{3}
\]
The second bound is on positive fermion degrees. The first
is a rough scalar bound with no affine zero. The scalar heat
contribution is extensive, so (2) alone does not justify
replacing the physical measure by (1).
