# A nonzero single-slot reading from a measured letter and a charged cell

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **0ebf7f755f5b5f1f94d14a5acd08077509e87057**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Four-axis running §§1–4](overlap_order_running_dec26.md)
  **ba6bc61899545c7db2ba84f64bdcf0d81f561da5**.
* [Fixed order §1](overlap_order_limits_dec26.md)
  **3d5c89f9b1486d69f80da15a82b4fbf4979b3406**.
* [Thread (1)–(5)](overlap_window_thread_dec28.md)
  **9dd6cd74c44df61fbc8a841018c1d9833b64a798**.
* [Borders (1)](overlap_window_borders_dec28.md)
  **abb3dd6279f794bf8fe8bf97120597322d28b53f**.
* [Four §1](overlap_window_four_dec28.md)
  **839ce6f9d79c714bc84074e225c212b7f32f2648**.
* [Birth §§1–2](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Linear (1)–(4)](overlap_division_linear_dec24.md)
  **46cb5a1bb46922831f48fca12c52cc5c390f9c41**.
* [Inverse (1)–(4)](overlap_division_inverse_dec24.md)
  **f12ef0115a40495304f9fa842698258455c299b8**.
* [Transport (1)–(4)](overlap_charged_transport_dec25.md)
  **78d58c4e625f6eebd70bb0d34e15bec3a3627bf3**.
* [Scalar (1)–(2)](overlap_charged_scalar_dec25.md)
  **3c4ac85e8fb875b02a9c89d58229b48954abe62f**.
* [Words (1)–(2)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Bands (1)–(5)](overlap_occupied_bands_dec24.md)
  **f7332454fb005e30cec2a97a8cb97eaced2631b5**.
* [Ends (5)–(8)](overlap_occupied_ends_dec24.md)
  **3c27ff60b3809220492baf75556549295d15ff1b**.
* [Rectangular (3)–(7)](overlap_occupied_determinant_dec24.md)
  **99ccc444c8cc938df7160bc6f07061d8c77ef898**.
* [Tree §§1–4](overlap_window_tree_dec25.md)
  **002b3d6d8e26d18537b122bae1a9df1d572a4d68**.
* [Match §§1–5](overlap_window_match_dec25.md)
  **e3d30da0d8f82675dcd1fe6be16ec830ece9209b**.
* [Log (1)–(2)](overlap_window_log_dec25.md)
  **91fa49214216fbdc19f27a2f64f049a6bca1aa07**.
* [Short §§4–5](overlap_short_distance_dec25.md)
  **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**.
* [Births §1](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.

## 1. The charged input

Use the signed coordinates of Scalar, $a_j=(n_0L^j)^{-1}$,
and the scale polynomial convention of Thread. We use the
representation of the unmarked input of Match §3 throughout.
We can use Inverse with this representation, keeping the real,
translated and reflected choices of Scalar on the charged
steps. In that case the following estimates hold for its
matrices, whether or not their short placements coincide
with those used to define the number $q_N$ in Births.
Write
$$
 \begin{aligned}
     H_j&=h^2 U_j,\qquad P_2=P_3/h^2,\qquad P_2 H_j=1,\\
     B_{t,j}&= L^{3(t-j)} C_{t,j}^{-1},\qquad
          \lambda_{t,j}= L^{3(t-j)}/c_{t,j},\\
     C^{-1}\frac{\beta_t}{\beta_j}\le\lambda_{t,j}
          &\le C\frac{\beta_t}{\beta_j},\qquad
     \|B_{t,j}/\lambda_{t,j}-1\|\le C_b x_j^{-b}
                              \quad (t\ge j,\ b>0).                 \tag{1}
 \end{aligned}
$$
Here $1$ denotes the identity on the two orientations, and
$P_2$ is the short pair reading in the **unweighted** signed
basis. In fact the unmarked hypotheses of Linear are preserved
by Match §3. The activated charges and the flag gains used
in Transport §2 are unchanged. The actual unmarked operations
of Match through order two have integer charge zero. Its
redistributions use the same charge projections, symmetry
averages and indicator identities as in that proof.
The two eigenvalues of every $M_j$ are positive, with common
eigenvectors $(1,\pm1)$ by Scalar. As in Thread use $D=5$, $m=4$, $J\ge6$ of Fixed order §1
and the four-axis comparisons throughout. For the signed
eigenvalue use Match §5 in the version of Four-axis running
§§2–4, with this Inverse construction as the first normalized
representation. Its test at level $i$ uses the two opposite
modes $\pm\pi(1,1,1,1)/n_i$ of the actual spin character.
Both readings have error $O(n_i^{-1}+p_i x_i^{-1/2})$ by
the first moment and short-tail comparison of Four-axis
running (5). Dividing at both ends gives the bounded ratio
on every interval. Four-axis running (1) gives the comparison
with $\beta_t/\beta_j$. The ratio of the eigenvalues of the
product differs from one by at most $C_b x_j^{-b}$ by
Transport (4), which gives (1).

Use $L^{-4}\sum T_j$ for a child average, with $T_j$
the ordinary singlet linear step. Its normalization for
a charged mark is
$$
         D^2_j=L^3L^{-4}\sum T_j,\qquad
         D^2_{t,j}=D^2_j\cdots D^2_{t-1},\qquad
         D^2_{t,j}H_t=H_j B_{t,j}.                                 \tag{2}
$$
The superscript labels the charge, with no squaring of an
operator. In particular $q_N$ times a sum of $Z_\sigma(x;N)$
over all descendants of a fixed level-$t$ cell gives there
$$
             b_t^* H_t (e_\sigma+\epsilon_t),\qquad
 b_t^*=q_N L^{N-t}\lambda_{N,t}\asymp \frac{a_t}{1+t},
                \qquad |\epsilon_t|\le C_b x_t^{-b}.                \tag{3}
$$
Indeed the $L^{4(N-t)}$ descendants give $L^{N-t}$
after (2). Use (1) and Births (2) for the bounds. No
smoothness is assumed across the boundary of this cell.

We use a flat comparison of $H_j$ at large $j$. Take the
zeroth order projected two-slot tensors of Tree separately
for the two initial signs. Write them $H^0_j$. Each has
exponentially summed coefficients with two position moments,
uniformly in $N,j$, and the exact corresponding unweighted
flat reading. There are regular realizations
$\widehat H^0_j$ by the canonical transports and cut of
Match §1, with the short reading corrected to one, for which
$$
                 \|H_j-\widehat H^0_j\|\le p_j x_j^{-1/2}.          \tag{4}
$$
At the bare step use the raw convention. To verify (4),
apply $D^2_j$ to the comparison at $j+1$. Up to
$p_j x_j^{-1/2}$ it returns the comparison at $j$.
There is no same-type contraction. The open ends in the
common frame give the tree tensor. The curvature and
transport replacements of Linear §3 on these localized
terms cost at most $C_L(1+b)^C\tau$ and unmarked hits,
the wave and the mask changes have the bound in Short,
Lemma 3. The latter proof applies to the projected slots
using their prescribed projections in Rectangular, with
the same end and tail estimates. On subtracting the
comparison at input the remaining part has zero reading.
It costs $C_A/L$ times its norm by Linear (1), including
its output reading. Dividing by the exact matrix in
Inverse (1) and subtracting the prescribed comparison
therefore gives the error recurrence with coefficient
$C'_A/L$ and forcing $p_j x_j^{-1/2}$. Here $C'_A$
uses the bound before $L,h$ in Tree §2, with the
letter weights restored on both sides. Take the coefficient
below $1/2$ as in Inverse. The geometric sum is bounded by
the right hand side of (4) by Short (1). This argument
needs no identification of individual thermal Fourier
coefficients with zero modes.

## 2. Where to read the opposite letter

Fix one sign $\sigma$. At lattice level $t<N$, at a
root $u$, take the flat tensor $H^0_t e_\sigma$.
On its left place one **raw** letter of sign $-\sigma$
at $u+d$, where $d$ is an integer offset in the covering
lattice. Leave a single matching color on the added
letter. In the full flat quasi-free graph of Bands (3)
contract it against the pair, taking the constant test on
the remaining slot. The two choices of the removed slot
have their exterior signs. The result is a spin matrix
$K_t(d)$ and the identity from the incident to the
remaining color. We use a column convention: its $b$th
column gives the coefficients on the remaining $X_\sigma$
basis when raw coordinate $b$ is inserted. On the cover
this computation uses Fourier integrals. Its only
singular symbol is locally integrable. There are $D<\infty$
and $c>0$ uniform in $t,N$ with
$$
         c\le\max_{|d|\le D}|K_t(d)|_{\mathbb H}
                 \le \sup_d |K_t(d)|_{\mathbb H}\le C.           \tag{5}
$$
The spin matrices here are quaternionic in the two
paired frames. For example in the two incident colors
that match the input, contracting one leg of an ordered
Weyl pair with a row $l$ leaves the other coefficients
$( -l_2,l_1)$ times the sign of that pair. Its alternating
matrix commutes with the paired real structure. The
same statement with displaced slots follows from the
intertwining of the projections and the two-point
contraction with that structure. There is one matching
color for any prescribed incident color.

Here is a lower bound which avoids any choice of a special
component at one predetermined neighbor. Pairing one
slot of the tensor with a constant and Fourier transforming
the other gives an ambient coefficient $A_t(p)$, suppressing
the color identity. It is uniformly bounded with uniformly
bounded first derivatives by Tree §2. For the plus pair
its plus component at $p=0$ is a unitary two by two
matrix by the ordered reading, and its minus component
there is zero. The creation by the occupied projection
has been removed in this statement. For the minus pair
exchange the two components and use the dual argument
for the removal. Indeed the total projected coefficient
is exactly the exterior pair on the selected band.
The derivative of this pair on a constant slot is the
unit alternating contraction, including the $J$ in
the creation convention.

For the graph $X_M$ of Bands with $M=L^{N-t}$, the
normalized transition contraction of creation then
removal is the matrix of the oblique projection
$$
                   \rho(p)=\begin{pmatrix}1&0\\ X_M(p)&0\end{pmatrix}
$$
with the removal index first in matrix notation.
This follows by writing the occupied columns as
$(1,X_M)^T$ over the plus bra. In the other order use
$1-\rho$. For a plus pair the row tested by the raw
minus letter thus gives $A_{t,-}-X_M A_{t,+}$.
For a minus pair the plus creation gives the dual
row with $A_{t,+}$ and the transpose of $X_M$ on
$A_{t,-}$, with the fixed $J$ rotation. Transposition
in position can reverse momentum. These changes preserve
singular values. By Bands (1)–(5) the principal alias has
$v_M(p)=2p/|p|^2+O(1)$ on the four-box history uniformly
as $p\to0$, and $X_M$ has equal singular values $|v_M|$.
Consequently the Fourier multiplier of $K_t$ has both
singular values at least $c'/|p|$ on a fixed small
punctured ball. It is bounded by $C(1+1/|p|)$ on the
whole torus.

In four dimensions these latter bounds give a uniform
$L^2$ upper bound and the former a positive uniform
lower bound. Outside any ball about zero the first
derivatives are uniformly bounded by the strip formulas
of Bands. Thus the family is precompact in $L^2$: cut
out a small ball at cost $O(\mathrm{radius})$ and use
equicontinuity on the rest. Finite Fourier projections
therefore approximate the family uniformly in $L^2$.
Take the error below half the lower bound. Parseval on
this fixed finite set gives (5). All calculations here
refer to the flat comparison on the cover. The actual
antiperiodic ensemble has not been inverted on a new
sector.

## 3. The surviving reading at the coarser end

Set $t=6s$. Choose any maximizing $d$ in the finite set
of (5), with the same choice at every root. At level
$t$ start with $H_t(e_\sigma+\epsilon_t)$ as in (3)
without $b_t^*$. Attach the raw letter of §2 on the left
with its Birth good mask. Transport its color and lift
sign from $u+d$ to $u$ and then up along the Thread
paths, with the tests there. Take the child average at
each step, including the first, with multiplier
$L^{3/2}$ per step as in Thread (1). Denote the resulting
two input columns at level $s$ by $Y_s$. Their free
index is at the assigned root of that level. Then
$$
 \begin{aligned}
         Y_s&=F_s A_s+G_s,\quad A_s=P Y_s,\quad PG_s=0,\\
         \|A_s\|+\|A_s^{-1}\|&\le C,\qquad \|G_s\|\le C/x_s
                           \qquad(s\ \text{sufficiently large}).    \tag{6}
 \end{aligned}
$$
Here $P,F$ are those of Thread, the output chirality is
$\sigma$ and $A_s$ is quaternionic. The incoming two
slots and the new raw slot have total charge $\sigma$
modulo four. All operations use that block. The scalar
array and scalar extraction vanish.

We give the argument that controls possible feedback from
the three-slot terms. Stop after a **fixed** number $m$
of steps, $1\le m<t-s$. As $s\to\infty$ the normalized
output there differs by $o_m(1)$ in the array norm
from the covariant realization of the following flat
calculation. Start with $H_t^0 e_\sigma$ and the added
letter. Use the full flat Wick rule with the additional
raw list in the first step. Thereafter use the projected
one- and three-slot rule, at zero additional wave. Keep
the child averages and the same factors $L^{3/2}$.

To see this, (4) and the error in (3) absorb any fixed
number of scale polynomials in the rough bound of
Thread §2. On the remaining input, use the length cut
and common domains of Short §4. The principal single
occurrence is now a polynomial of degree at most three.
There is no splitting into independent labels or discarding
of its open triple. Each Wick term contains at most one
contraction. The sums with exponential position weights
are bounded at fixed $m$ by the argument of Short (13a):
there is one initial marked root, the extra offset has
length at most $D$, and each kernel has an exponential
row sum in parent units. Center changes compress the
previous distances by $L$ up to an additive fixed constant.
Products from a single marked occurrence require no sum
over disconnected mark locations. The omitted long tails
cost $p_j e^{-c_L b}$, decreasing the rate for the fixed
number of steps if needed. On the short ball all reference
projections and ends, the contraction and the paths have
the flat replacement error $p_j\tau(x_j)$ by Linear §3,
Birth §2 and the proof of Short (14). The mask, wave and
nonprincipal estimates there apply with the rooted hit
of Thread §2, yielding $p_j x_j^{-1/2}$ after enlarging
the polynomial. These arguments include the derivatives
and position moments. Since $m$ is fixed, the total error
tends to zero uniformly in $N>t$. The comparison tensors
can be put on the common rectangle with their own endpoint
transports. For a bounded exponential position norm the
leading array cost is bounded independently of $j$, by
the path and cover estimate of Match §1. The impact of
their positive normalized derivatives tends to zero.

For the flat operation consider the functional on a one-
plus three-slot increment that fully contracts to one
slot with the current quasi-free graph, and takes a
constant on that slot. Here the two terms in the increment
have degrees one and three, respectively. Include both
orders of rectangular contractions with their exterior
signs. This functional is preserved exactly by one
normalized flat step. In fact every previous pair
contraction is the sum of the step contraction and the
full new contraction on the two transmitted ends. This
is Rectangular (7) followed by the bra identity on the
two-letter word, as in Short, Lemma 4. For a surviving
letter the transmitted constant gives $L^{-3/2}$,
canceled by the normalization. To check the two-letter
identity on the cover one may first use finite meshes
with no zero momentum and pass to the integral. The
symbols at their possible poles are bounded by
$C(1+1/|p|)$ and the small-ball sums have the corresponding
integrable bound by lattice shells. The claim follows by
the three possible placements of the surviving letter
and by linearity. The normalized functional is independent
of the position of the child. Thus at depth $m$ the full
flat functional still gives precisely $K_t(d)$.

More quantitatively let $T_m$ be the open triple there.
In a fixed small exponential moment as in Tree §2 it obeys
$$
                    \|T_m\|_{\rm exp}\le C\rho^m,\qquad 0<\rho<1 .
$$
Each of the three free rows has sum at most $CL^{-3/2}$
and the normalization is $L^{3/2}$. The exponential
for the three output positions is paid by the three
end displacements and the compressed input positions.
Hence one can take $\rho=C L^{-3}$ below one, with
the constant for the initial tensor allowed to depend
on $D$. The full graph contraction on this triple has
norm at most $C\|T_m\|_{\rm exp}$ by the uniform absolute
integral of the symbols. The flat one-slot tensor
therefore has constant reading $K_t(d)+O(\rho^m)$.
Its difference from the flat part of $F_{t-m}$ times
this reading tends to zero exponentially in $m$. Indeed
subtract the latter at each step. On the difference use
the flat zero-reading contraction of Thread §3 in exponential
norm. The newly contracted triple and the change of the
reading cost at most $C_L\rho^{m-1}$ by the one-step
contraction bound and the scalar test above. A geometric
convolution gives $C\theta^m$ with some $\theta<1$.
Lifting back to the array gives, at that depth,
$$
       F_{t-m} K_t(d)+O(C\theta^m)+o_m(1).                         \tag{7}
$$
The constant in the middle bound is independent of $m$,
using the common exponential rate on the triple and
the one-slot difference and the leading cost of the
covariant realization. In (7) take the rates of the
single and triple inherited operations small before $L$,
using Ends for the open rows. A contraction to one end
uses a bounded flat pair kernel at fixed $L$ and inherits
the exponential weight just on the remaining row. All
fixed-$m$ lift and cut errors are in the last term.

Apply Thread (2) from $t-m$ down to $s$. The first term
of (7) has reading with least singular value bounded
below uniformly by (5) and Thread (2). The norm of the
transmitted error is at most $C'\theta^m+o_m(1)$.
First choose $m$ large enough and then $s$ large enough.
This proves both bounds on $A_s$. For the final remainder
use Thread (5) after the initial $m$ steps. The full norm
is bounded at all intermediate steps, and each step
contracts the old complementary coordinate by $1/4$
with forcing at most $C/x_s$. This proves (6), including
the quantitative bound needed before another raw birth.
The paired reality follows from the one-slot rule of
Thread, the two-slot reality of Scalar and the real
paths. In particular the high-norm reading cannot be
lost by choosing a real rather than complex shift
in Borders.

## 4. Returning to a singlet pair

For charged singlet arrays of bounded norm with one mark,
(1)–(2) imply
$$
       \|D^2_{t,j}\|\le C\lambda_{t,j}.                            \tag{8}
$$
Split into $H_i v+G$ with $P_2 G=0$ at each scale.
On the first part use the exact matrix in (2).
The complementary part and the extra reading from $G$
have combined cost at most $\theta\|G\|$ with
$\theta<1/2$ by Inverse (4) and the choice of $L$.
Sum the extra readings with (1), using
$\lambda_{i,j}\le C\lambda_{t,j}$ for $j\le i\le t$.
This proves (8) for arbitrary lengths.

We give a useful consequence. At level $s$ take a translated
charged coefficient $J_s$ of either of the following forms.

1. A masked raw pair at that level, summed over color, times
   a bounded number.
2. A masked raw slot at the assigned root on the left of
   $Y_s$ of (6), contracting the free adjoint index, with
   bounded spin coefficients respecting the paired frames.

Both the number in item 1 and the spin coefficients in
item 2 are chosen from the deterministic data before
sampling any links or tags, as in Thread §2.
Use $D^2_{s,j} J_s$ to include the raw attachment in the
**first** step. Let $v_s$ be the ordered constant pair
reading in the flat rule. For the second form take it by
replacing $Y_s$ with just its one-slot reading $A_s$
in that exterior product. Use the signed unweighted basis
and no extra symmetry divisor. Then
$$
       D^2_{s,j} J_s
          =H_j B_{s,j}v_s+o(1)\lambda_{s,j}
         \quad(s\to\infty,\quad j\le s/2) .                         \tag{9}
$$
The norm of the error is uniform in $j,N>6s$ and the bounded
spin coefficients. Indeed $G_s$ in (6) costs $p_s/x_s=o(1)$
on attachment. At fixed first depth $m$ use the flat
comparison of §3. In this application there are just two
same-type slots. Their flat contraction vanishes. The flat
open product preserves exactly the ordered constant
reading under $D^2$, by Ends. Its difference from the
flat tree tensor with that reading contracts at each
step by Tree (2) in the exponential norm. The initial
norm is uniformly bounded since the leading tensor of
$F_s$ has the bound of Thread §3. Thus after $m$ steps
the result differs from $H_{s-m}v_s$ by at most
$C\theta_1^m+o_m(1)$, $0<\theta_1<1$, by (4).
Also $B_{s,s-m}=1+o_m(1)$ by the same fixed-step
comparison applied to $H_s$ itself. Propagate the
difference with (8), use (1) and then let $m$ tend to
infinity. This proves (9). In general the flat shapes
of a newly attached pair and $H_s v_s$ need not agree
at the step of attachment.

These estimates concern a single distinguished mark.
Using (9) against other measurements requires control
of the contributions where their labels have already
joined in the marked integration.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
