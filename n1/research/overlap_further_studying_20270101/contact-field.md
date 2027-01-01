# Identification of the contact in the presence of ordinary fields

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Use the same tree and conditional original marked estimates as
[the separated comparison](contact-limit.md). Independent review pending.

A test with the same chirality at every insertion sees only a saturated
sector. We now allow both chiralities and current probes. The proof uses
the actual linear maps with their exceptional arrays. No assumption that
the separated chiral square is nonzero is needed.

## 1. Statement

Consider a translate of a fixed finite sum $B_x$ of two **centered**
negative gluino slots at bounded lattice offsets from $x$, with smooth
gauge coefficients on a bounded stencil and the spin seams. Assume a
gauge singlet, with all translated stencils the same in local lifts.
The coefficients are independent of the cutoff in these units. The
positive version works with the two chiralities interchanged. At identity
links replace the slots by one common constant spin-color variable, in
the exterior algebra. Write its value as $c_B M(0)$, where here $M(0)$
means the one-site negative mass bilinear, without smearing.
Color invariance and the alternating two-spin space imply this form.

Let $W_N$ be any fixed number of separated physical bilinears and
curvature–gluino fields in the original prescription with bounded
reference vectors. Use fixed smooth profiles, the supports of all
labels separated from each other and the support of $f$. Then at
fixed selected period,
\[
 \omega_{d,N}\left(z_N\sum_x f(a_Nx)
             [B_x-c_B M_x]\,W_N\right)\ \longrightarrow\ 0 .         \tag{1}
\]
Here $M_x=M(\delta_x)$ and $z_N$ is the original moving mass calibration.
The statement allows any additional finite number of these calibrated
two-slot stencils on separated supports. It concerns the full functional.
It is not a statement of convergence after arbitrary gauge multipliers.

For $B_x=L_x$ of [the clover computation](index-contact.md),
$c_B=1$ by its directed-neighbor formula. The two slots in $L_x$ are at
distinct sites, so the ordinary clover expression already equals the
centered one. Use the centered $M_x$ when applying (1) to the full
functional. On the saturated degree in the earlier calculation this
distinction had no effect.

## 2. The constant reading on a fixed number of finest steps

We give the detail that a norm estimate alone misses. A stencil
with zero constant reading at the bare scale can regenerate a pair
reading on a later step. We must show that the **sum** of such
contributions tends to zero.

Divide $B_x-c_B M_x$ by $h_N^2$ as a raw column and give it the
same first-order coefficient $b_N^*$ as in
[the propagation argument](contact-limit.md). Put $Z_s=G_s/b_s^*$.
The coefficient norm of the raw column is bounded since its support
is fixed, the derivative units tend to zero, and the exceptional
occurrence is paid by the flag bound of
[Insertions §2](../overlap_adjoint_20261205/overlap_division_insertions_dec24.md).
If the slots lie at distinct sites, include the paths to the common
anchor. This adds only bounded first and second moments. At birth each
raw leg uses the corresponding open row at its own position. The
two same-type legs have no mutual contraction in the principal term.
The regular and exceptional estimates for their full tensor use
[Linear §§2–3](../overlap_adjoint_20261205/overlap_division_linear_dec24.md),
including the distance weight in (3) there. The connected estimate for
several labels has the same fixed extra support cost. In particular
the argument of [the pair proof §1](contact-limit.md) for boundedness
of $Z_s$ applies.

For every **fixed** $j\ge1$,
\[
                P_3^{\rm c} Z_{N-j}\longrightarrow0.              \tag{2}
\]
Here the reading is taken with the profile constant. To verify this,
first consider one regular tensor of two same-type slots joined to
the root by paths of bounded length, with constant coefficients in
that frame. Use the principal occurrence of Linear §2. All other
occurrences, including the wave change and packing output, cost
$o_{L,h}(1)$ in the one-step norm as $x_{N-j}\to\infty$.
A principal contraction to no slots would have charge zero, which
is forbidden. The remaining principal term has the two open ends.
On the common short ball their replacement by the actual flat open
kernels with canonical transports has error
$C_{L,h}(1+b)^C(t+t'+e^{-c_L b})$ in that norm by Linear §3.
Here $b,t,t'$ are the block cover and derivative units of that step.
The error tends to zero. An initial smooth gauge coefficient can be
replaced by its value on the identity in this argument. On a fixed
tree in the stencil, the other gauge elements are products of finitely
many plaquettes of chord at most $t$ after gauge transport. The value
error is $O(t)$ and every positive normalized derivative has at least
one factor $t$. The change between the fine and canonical transports
has the stated short-ball cost. This replacement uses gauge covariance
of the full tensor with both endpoints.

For precision about iteration, truncate the flat end displacements to
a radius $R$ in lattice units. Their omitted **weighted** norm is
$C_L e^{-c_L R}$ with a decreased exponent, by Linear (2), including
the second moments. For fixed $R$ the retained coefficients have
bounded support and use fixed paths, after the canonical transports
just described. The larger common good-ball indicator may be returned
to the smaller support. The difference requires a failing flag in
the larger ball and is estimated by the restoration bound of Linear
§2, with its original test left on the smaller support. Equivalently
keep the larger indicator for the next principal occurrence and
restore it in the next common ball. The omitted terms are bounded
by the full linear estimate on each of the remaining finitely many
steps. Hence for fixed $j$ the error in using the composed numerical
open kernels in the constant reading is at most
$C_{L,h,j}e^{-c_{L,j}R}+o_{L,h,j,R}(1)$. One takes the cutoff limit
first, then $R\to\infty$. The finite child sums and division by
$b_s^*/b_{s+1}^*=L\lambda_s$ cost bounded factors here.

On the complete flat sums the zero-momentum row at **each** fine
position is $L^{-3/2}$ times the zero band inclusion by Linear §3.
This statement includes the initial raw row. Thus the alternating
constant reading on two open legs is just $L^{-3}$ times the input
reading before summing children. It vanishes at every one of the
$j$ steps. This proves (2) using the supplied open-end identity,
without an identification of the interacting theories at two
different cutoffs.

## 3. Sum of regenerated readings

Write $Z_s=D_s p_s+E_s$ with $p_s=P_3^{\rm c} Z_s$ and the **original**
profile columns. As in the pair proof the readings are independent of
the root. For $s\le N-2$,
\[
 p_s=(L^3M_s/\lambda_s)p_{s+1}+e_s,\qquad
 |e_s|+\|E_s\|\le\theta\|E_{s+1}\|,\qquad
                     \theta=C L^{-9/10}<1 .
\]
The norm of the first output is bounded uniformly. In particular for
$j\ge1$, $\|E_{N-j}\|\le C\theta^{j-1}$. By
[Running witness (2)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md)
products of the coefficient matrices are bounded. Therefore for
$s<N-j$,
\[
              \|Z_s\|\le C\left(|p_{N-j}|+
                                    \theta^{j-1}/(1-\theta)\right).
\]
Take $N\to\infty$ at fixed $j$ by (2), then $j\to\infty$.
This proves decay of the full linear array at each fixed level.
A single complement contraction without (2) would leave an error
depending on the fixed block factor.

## 4. Separated products

Use independent labels as in the pair proof, distinguishing the
difference in (1). The linear cost of that label tends to zero at
every fixed level, and satisfies the uniform weight-three bound.
Other labels obey the original bounds. Tag the subsets of labels
that contain the distinguished one. All incoming nonlinear terms
with such a tag have one distinguished factor. The estimates
[Connected (2)–(3)](../overlap_adjoint_20261205/overlap_division_connected_dec24.md)
hold for the tagged sum, by multiplying that factor by its own bound.

For each tagged pair the forcing of Collision (4) tends to zero
at every fixed level. Its projection-free recursion contracts by
$C L^{-3/10}<1$ and the forcing is bounded by
$C L^{-17s/100}$. First stop at any fixed larger level and then
send the stop to infinity. This shows decay of the paired remainder
and removed reading at each fixed level. The reverse lift at a
fixed level is a finite sum of those readings. For higher degrees
use induction on the number of labels. The forcing in Collision
(10) consists of products of lower degrees, one tagged, and the
linear factor in the radii norm is $C L^{-1/5}<1$. The uniform
tail is given by [Collision (11)](../overlap_adjoint_20261205/overlap_division_collision_dec24.md).
Thus all tagged arrays tend to zero at the terminal level.

Scalar terms of degree two and higher have a summable uniform tail
by [Scalar (5)](../overlap_adjoint_20261205/overlap_division_scalar_dec24.md)
and the tagged terms vanish at each fixed level by the same bounds.
The subtracted local terms vanish for disjoint supports. The linear
scalar of the distinguished label vanishes by charge. The terminal
absolute estimate with one tagged term in each contributing product
now gives (1). Undoing the bounded singleton subtractions of the
ordinary physical labels makes no difference. Repeating the estimate
one label at a time handles several replacements.

With the matched limiting fields of
[Comparison (7)](../overlap_adjoint_20261205/overlap_current_comparison_matching_dec26.md)
this identifies the separated contact in the thirty-field experiments,
including neutral mixed probes. It does not give convergence against
arbitrary bare high-dimensional composites, nor products of two
contacts on a common support. Its analytic dependencies are those of
the cited construction, including the comparison and threshold inputs.
