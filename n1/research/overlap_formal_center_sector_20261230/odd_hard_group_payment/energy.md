# Energy retained by the compulsory products

Use [the conventions and hypotheses](README.md). In this note $U$ is fine
and $V$ is held coarse, as in N pp. 110–160. Write $b=b_s$, $y=x_{s+1}$,
$g=y^{-1/2}$, $S=S_y$, $t=gS$, $t'=\tau_s$, $1/2\le t'/t\le2$ after
delay. Let $r_p,r'_q$ be the corrected fundamental chords, $n_e$ the
chord of $V_eQ_e(U)^{-1}$ with the actual predictor sample and inverse.

Use the partition N (10.10) at physical locations. A typed seed is
a selected large fine face, a selected large noise bond or an actual
flagged output site. A flag means incidence to a face $r'_q>t'$.
Let $P$ be one connected component of intersecting $500b$ seed halos
in coarse units. Let $m_P$ be its seed count, $F_P,N_P,D_P$ its
three typed lists. Count every face once in positive orientation.
Put
$$
 \begin{split}
 R_P&=\sum_{p\in F_P,\ r_p>t}r_p,\qquad
 J_P=\sum_{e\in N_P}n_e^2,\qquad
 T_P=\sum_{q:o(q)\in D_P,\ r'_q>t'}r'_q,\\
 U_P&=S^2m_P+\sqrt y\, S(R_P+T_P)+yJ_P.                         \tag{1}
 \end{split}
$$
Here $o(q)$ is the canonical origin. All four corners of a failed
face belong to the same $P$. For the compulsory product $\mathcal B_P$
of N §11.1 in the complex parameter convention of A/components,
$$
                         |\mathcal B_P|\le e^{-c_L U_P}.          \tag{2}
$$
This holds at evaluation before any field supremum. The estimates
of [integration](integration.md) give the collective losses on
differentiated regular terms. The extra weights are never differentiated.

## 1. The cut energy identity

Use Odd/charts 74–134 for rank-four periods $\mathfrak b$.
On the cover set $q_n(v)_i=\lfloor(v_i+(n/n_0-1)/2)/n\rfloor$
and choose strictly upper triangular $T$ with $T+T^t=\mathfrak b$
over $\mathbb F_2$. Lift the fundamental bond $vw$ by the sign
$(-1)^{q_n(v)^tT(q_n(w)-q_n(v))}$. The face is the corrected face
in the shifted double-wrap representative. First use the cochain
change of F/anchors with the corresponding spectators for any other
representative of those periods. Translation by $na$ acts by endpoint
signs $(-1)^{a^tTq_n(v)}$. The composition discrepancy is a common
central sign. Since $q_{Ln}=q_n\circ\pi$ for the centered parent,
internal bonds have lift sign one and crossing bonds the coarse sign.

In N §§7,10 the two patch endpoint signs transform every possible
pair and path. The objective values and eligibility are invariant.
The minimizing frame and each available axial frame transform at
their endpoints. The actual tag is shared on the physical period.
The noise transforms by conjugation at its initial site and reversal
uses the same sample. Hence N (10.1)–(10.6) apply on a lifted box.
In particular with constants $C_J$ fixed before $L$
(N’s smoothing index, independent of the UV depth, A/stationary 16–21),
$$
        r'_q\le \sum_{e\in\partial q}n_e+
               C_JL^{-2}\sum_{p\in{\rm Box}(q)}r_p.               \tag{3}
$$
Each box has at most $C_JL^4$ faces and the overlap is at most $C_J$.
This includes the sample branch by the lower bound on its failed
mean objective, N p. 113. Likelihood factors remain in force.

All curvature rows in (10.7) use Lie coordinates. The deck action
on them is trivial and local frame changes orthogonal. Transpose
each path with its inverse transport and the same oriented endpoints.
For clipped vector $v^0$ and the pullback and complementary rows
$M_R,N_R$, the auxiliary quadratic sum on one period is
$$
 \tfrac12\{\|M_Rv^0\|^2-\|v^0\|^2+\|N_Rv^0\|^2+
 \langle v^0,(1-M_R^*M_R-N_R^*N_R)v^0\rangle\}=0 .
$$
The linear terms cancel by the same transpose. Keep every fine,
noise, coarse, mismatch, complement and defect row of (10.9).
Cut by lifted length before multiplication. The full-minus-cut
pairs with their actual selectors remain separate optional terms.
No isometry identity on curved links is needed.

## 2. Localizing the stronger price

Within $P$ join at incident distance $\le20b$ for energy accounting.
Use one such component $A_0$, with count $m$, and restrict the sums
in (1) to it. Sum the six rows in each channel at anchors through
$H_2(A_0)$, the neighborhood of radius $2b$. Their numerical ranges
are $\le b/50$, with fixed endpoint allowances. These regions are
disjoint. The prerequisites of N Lemma 10.3 hold through $H_5$
on the nonzero branches of §3. Thus a large input or selector
witness actually used below has its positive row in the same sum.

Here are the absorptions in the proof of (10.11) that retain the
chord. Denote the sum before the channel average by $E$.

1. A fine seed has $r_p\ge\delta_{\rm fine} t$. Up to $t$ the
   direct square and $|v_p|\le C_J L^{-2}t$ leave $c_J t^2$.
   Above $t$ the linear price leaves at least $3b_f t r_p/4$
   at large $L$. For a dropped second component count small
   inputs once per failed row. A witness $u$ has $r_u>t$ and
   serves at most $C_J(1+\log(r_u/t))^4\le C'_J r_u/t$ rows.
   For large inputs sum the native transported column. Together
   the losses are $\le C_J L^{-2}tR_{A_0}$. Noise seeds have
   $n_e\ge W_0t$ and the noise square leaves $c_J n_e^2$ for
   $W_0$ large. Other noise squares and the complement are
   nonnegative.
2. The coarse second component cancels. For $r'_q\le t'$ lose
   at most $C_J t^4$ per row. For $t'<r'_q\le\delta_*$ retain
   $c'_d t'r'_q/4$ by (10.12). For $r'_q>\delta_*$ include the
   possible negative term in the affected-row loss below.
3. Put $\lambda=g^{0.98}$. A mismatch or defect anchor within
   $0.8b$ of an input above $\lambda$ is affected. Otherwise
   use the patch of radius $<0.6b$, inner radius $0.4b$, in
   N pp. 117–118. Equation (3) and (10.6) give fine and copied
   logarithms of size $C_L b\lambda$ in one gauge there.
   Extend the inner logarithms by zero to apply (10.13) on
   the cover. Truncation costs an exponential in $b$ and the
   change of transport costs the first length moment times
   $C_L b\lambda$. The linear terms of the mismatch cancel,
   leaving $C_L t((b\lambda)^2+e^{-c_L b})$ per row. The
   defect costs $C_Lt^2(b\lambda+e^{-c_L b})$ by the full
   flat identity on the bounded output vector. With at most
   $C_L b^4 m$ rows these losses and the small coarse loss
   are $o(t^2)m$, since $b^6\lambda^2/t$, $b^4 e^{-c_L b}/t$
   and $b^4 t^2$ tend to zero.
4. Let $v$ count inputs above $\lambda$ in $A_0$. The affected
   rows, including the third coarse range, lose at most
   $$
    C_JL^{-2}tR_{A_0}
      +C_Jt\!\!\sum_{e\in N_{A_0},\,n_e>2W_0t}n_e
      +C_Lt^2 b^4 v.                                             \tag{4}
   $$
   N (10.14) uses the fine row of $M_R$ followed by a curvature
   column, the noise row bound and (3) with bounded reuse.
   Bounded inputs cost $C_Lt^2$ at each of at most $C b^4v$
   affected anchors. Choose $L$, then $W_0$ so the first two
   costs including the selector loss consume at most half of
   the respective fine and noise prices. Since
   $tR_{A_0}+J_{A_0}\ge t\lambda v$ and $b^4t/\lambda=o(1)$,
   the last term costs an arbitrarily small further fraction.
5. For third-range $q$ in the sum drop from (3) inputs $r_p\le t$
   and $n_e\le2W_0t$ at cost $C_Lt\le\delta_*/2$. Thus $r'_q/2$
   is paid by the two large sums. Multiply by $t$, sum in $q$,
   use bounded overlap and $tn_e\le n_e^2/(2W_0)$ to get
   $$
         t\sum_{r'_q>\delta_*}r'_q
              \le C_J(tR_{A_0}+J_{A_0}).                         \tag{5}
   $$
   Spend a fixed fraction of the retained right side. Together
   with the second range this pays $c_L t T_{A_0}$. Each flag
   costs another fixed fraction since $t'\ge t/2$ and there are
   four corners per face. Split off a seed unit $c_Lt^2$ for
   each fine and noise seed from its own price.

After the $o(t^2)m$ loss this proves
$$
          E\ge c_L\{t^2m+t(R_{A_0}+T_{A_0})+J_{A_0}\}.           \tag{6}
$$
A winding component uses a sum of local estimates and physical
multiplicities. There is no common axial gauge on that component.
The same bound holds after the normalized channel average, with
one count per physical seed.

## 3. After deletion of optional defaults

Use the product in N pp. 137–138. Include (10.9) through $200b$
less selected affine squares, the nonpositive reference residual
from (11.2), the paired local logarithm in (11.4), frozen deficits
and required likelihoods. Retain every partition location through
$300b$ including defaults, and every eligible (11.1) factor there.
Record eligibility even when a selected incoming $K$ suppresses
it. Keep all broad charts and Haar ratios through $304b$. The
$8b$ evaluation and $30b$ decision margins fit inside $500b$.
A required logarithm outside its chart makes the product zero.
No unselected exterior default is needed.

All non-tree links through $10b$ are frozen. A selected affine
square has a potential active input and anchor at least $9.9b$
from the seeds. It never subtracts from (6). In the remaining
annulus all $205b$ prerequisites hold. The copied faces are flat
or copied corrected faces on the lift. The frozen logarithm
extension N (10.16) agrees on the protected arguments by (10.6).
Corollary 10.4 thus applies, counting each row once on the union.
The annulus error per seed is at most $C_L b^6(t^3+t e^{-c_L b})$,
which is $o(t^2)$. Overlapping required neighborhoods already
belong to a single product.

Multiply by $\Re\beta\ge y/2$. N (11.3) with A/components 126–202
extracts the common bond normalizer once. The remaining local
window logs, frozen deficits, branch likelihoods and chart factors
cost at most $C_L(1+b)^4(1+\log y)m_P$ in the logarithm. There are
$C_L(1+b)^4m_P$ positions, the window blocks have bounded local
log at fixed $L$, the tag likelihoods are bounded and the frozen
deficits cost at most a fixed power of $y$ each. Since
$(1+\log y)^k=o(S^2)$ for every fixed $k$, this proves (2).
