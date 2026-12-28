# The elementary and retained parts of the same gluino deletion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **d183397cc627d42af73e3311c399e582060f92a0**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Full output (1)–(3), input b12ea83a882730753f00c0a3991c0cb5663a3173](overlap_equation_output_dec27.md)
  **4c774a49316f83f6f41c1f94b79fc7882073fef5**.
* [Cells (1)–(6)](overlap_equation_cells_dec27.md)
  **af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Deletion (1)](overlap_composite_contacts_dec25.md)
  **02e29204efe6f5ff3735143eb36d3046fb870056**.
* [Contacts (1)–(3), (5), (8)–(12)](overlap_equation_contacts_dec27.md)
  **6cedeb16068724934f00b64d74d5d7a1912d32c1**.
* [Joint (3)–(4)](overlap_coincident_marks_joint_dec26.md)
  **a3348140cdf037f67baf19cd973978ded77665be**.
* [Force §2](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Hits (1), (3), (5)](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Incidence (4)](overlap_absolute_incidence_dec27.md)
  **e70debad426b8097ac39889fa02a54cab85f3ee5**.
* [Absolute (1)–(5), (9)–(10)](overlap_absolute_ward_dec27.md)
  **b32307c546a36d3abd8fbba5aa6858bae6acee8d**.
* [Application (1)–(4), (9)–(11)](overlap_equation_application_dec27.md)
  **dec450381688d2fd4f7a8bd12cf6a28cea29098d**.
* [Parts (1)–(3)](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Coefficients (2)](overlap_equation_coefficients_dec27.md)
  **0a46259bb8712ea3a6703948eb1bdb45b4abc0fb**.
* [Matrix (1)–(2)](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Hybrid §4](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Rows (1)–(3)](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.

## 1. Which term differentiates an elementary slot

Take the coefficient measure $\nu$ of Full output,
including the entire history from $t$ and the centered
output in its exterior Hilbert norm. Keep the original
measurements and fixed positive widths there. Use
both charges in the full gluino equation $\mathcal E_1$
on a lifted smooth spin test $f$. Take the plus output,
with its reflection for the other spin. Use the
current multiplier $Z_N=k_1/(a_N\Lambda_N)$, spacing
$a=a_N$, $M=a_0/a$, inverse coupling $y=x_N$, original
clover $F(o)$ and the units $h_N,t_N$ of Contacts.

In Cells (1) write the source of $Z_N\mathcal E_1$
as $\theta=D^T u$ for the half-overlap $D$.
Explicitly, with the odd source of this one insertion
on the left, $u^T$ contains that source times the row
$$
        \frac{2 Z_N}{h_N t_N}
               f(ao)\,\gamma(F(o))\cdot P_+
$$
at each microscopic site $o$. Here $P_+$ is the
positive chirality projector and the dot is the
adjoint metric of Contacts. Use $C$ for the charge
matrix, $r=\sqrt a V^T\eta$ for the ordinary column,
$F^T\xi$ for the equation column before $D$ and
$z=B_t^T\zeta$ for the output. The matrix $F$ without
an argument here is the row matrix of Cells, distinct
from the clover. Write $\Phi$ for the centered word
map of Words and $\Psi$ for the occupied ket.

Keep the part of Cells (1) linear in the distinguished
source. It equals the same integrand at $\theta=0$
multiplied on the left by
$$
 \boxed{\displaystyle
       u^T C^{-1}r
        +u^T D C^{-1}F^T\xi
        +u^T(1-D)C^{-1}z .}                                      \tag{1}
$$
This is a polynomial identity before every link
average, with the mixed elementary and output factors
kept according to Cells. In fact the part linear in
$u$ in $\Phi(\Psi;D^T u+r+z)$ is
$$
           u^T(1-D)C^{-1}(r+z)\,\Phi(\Psi;r+z).
$$
To see this on an ordered coefficient, put the
distinguished letter first. Deletion (1) removes
the $j$th spectator with sign $(-1)^{j-1}$.
The same sign places its source first among the
spectators in the last display. The direct blocks
in Joint (3) give $u^T DC^{-1}(r+F^T\xi)$, since
$C^{-1}$ is skew and the sources anticommute.
The two coefficients of $r$ add to $C^{-1}$.
The physical and output letters were mutually
centered so no such block is added for $z$.
The common field-order conversion on $l$ odd
labels is $(-1)^{l(l-1)/2}$, giving relative
minus on a deletion. This computation uses no
inverse on a kernel line.

Write $\delta_{\mathcal E_1(f)}$ for the deletion
of Contacts (1). Use the notation
$\nu(Z_N\delta_{\mathcal E_1(f)}u_Y)$ for the
coefficient of the last summand of (1), with
$u_Y$ the centered output pullback as in Contacts
(3). Equivalently this deletes one output letter
in the ordered remaining word, after the selection
of the other mixed blocks. It does not act on the
coefficients of those blocks or on a slot already
consumed by one. Let $L$ denote this measure in
the calculations below. Then for any $\epsilon>0$,
$$
 \begin{aligned}
 \|\nu(Z_N\mathcal E_1)-L\|_{\rm TV}
       &\le C_{\epsilon,t,d}\, a^{1/2-\epsilon},\\
 \|L-W_*(\widehat Z\,dH)\otimes\nu_{Z_N\mathcal E_1,t,N}\|_{\rm TV}
       &\le C_{t,d} e^{-c y^{1/5}\log y}.                         \tag{2}
 \end{aligned}
$$
Here $W,\widehat Z,H$ and the marginal are those of
Full output. The first estimate holds separately
for the first and second summands of (1).

For the second summand this is the direct
$\xi,\theta$ incidence of Cells §3. The first uses
the same proof as its $\theta,r$ bound, with the
identity in place of $D$. Indeed after fixing the
endpoint of this path the coefficient cost is at
most $C_\epsilon a^{-1/2-\epsilon}$ by Force §2,
with the root now fixed. The site weight is
$a^{5/2}$. There is no remaining Ward letter.
For $m\ge1$ paths Cells §2 and the empty-event
bound there give the power
$m/2+\mathbf1_{\{m\ \mathrm{odd}\}}-1/2\ge1/2$
before the arbitrarily small losses. Every mixed
output hit gives at least another $3/2$. This
argument also applies to the two kernels $1-D$
and $D$ on $r$ separately by the triangle inequality
and Cells §3. It retains the combined equation
subtraction and shared noise. The second line of
(2) follows by Cells (2) on the original linear
insertion. The first line alone would give no
bound for the retained contact itself.

## 2. All six comparisons on coincident positions

Use the actual rows $b_i$ in order product, Bianchi,
force, collar, kinetic, overlap, and the full gauge
equation $\mathcal E_2$ of Rows. In this section
the common mask is one. Use the relative link
coefficient $q_N$, the gauge coefficients $e_N^i$
and the divergence coefficients $\kappa_N^i$ of
Parts. Write $P_i$ for the first current in Absolute
(2) with the **positive** central test derivative
$\partial^c f$. Thus for $J_N$ of Matrix with its
gamma trace $J_N^\flat$ and complement $J_N^\sharp$,
$$
 P_i=-r_N(\kappa_{N,1}^i-\kappa_{N,2}^i/2)J_N^\sharp
             -\ell_N^i J_N^\flat,\quad
 r_N=\frac{k_1}{\hat u_1-\hat u_2/2},\qquad
 \ell_N^i=\frac{k_1\kappa_{N,2}^i}{\hat u_2}.
$$
The two entries of $\hat u$ are the bare current
coefficients. The same positive profile derivative
is understood on every current below. Let
$\mathcal Q$ be exactly Hits (1), with its own
factor $Z_N$. For each coefficient,
$$
 \boxed{\begin{aligned}
 \big\|\nu(Z_N b_i)-\tfrac{e_N^i}{q_N}L
       -\mathbf1_{\{i=6\}}\nu(\mathcal Q)
       -\nu(P_i+\tfrac{e_N^i}{q_N}J_N)\big\|_{\rm TV}
   &\le C_{t,d}\big(e^{-c y^{1/5}\log y}+M^{-1/20}\big),\\
 \big\|\nu(Z_N(\mathcal E_1-\mathcal E_2))
       -(1-q_N^{-1})L-\nu(\mathcal Q)
       +q_N^{-1}\nu(J_N)\big\|_{\rm TV}
   &\le C_{t,d}\big(e^{-c y^{1/5}\log y}+M^{-1/20}\big).
 \end{aligned}}                                                     \tag{3}
$$
These bounds apply before selecting **any** output
coefficient and with no separation of supports.
In each line the term in $\nu(\mathcal Q)$ can be
left inside the error at cost $C_{t,d}/\sqrt{\beta_N}$
by Incidence (4), with $\beta_N$ the top inverse
coupling. In particular the deletion required by
(3) is confined to the retained output. No
elementary term in the input is changed.

To prove the first line use Contacts (8)–(9) with
the polynomial list empty and observation $t$.
There is no incident polynomial term. Its exact
gluino operation is the whole equation on the
unmeasured output by Contacts (2)–(3). In the
notation of Full output this gives
$$
 \big\|
 \nu_{Z_N b_i,t,N}
 -\tfrac{e_N^i}{q_N}\nu_{Z_N\mathcal E_1,t,N}
 -\nu_{P_i+(e_N^i/q_N)J_N,t,N}
 \big\|_{\rm TV}\le C_{t,d}M^{-1/20}.                             \tag{4}
$$
Tensor by the bounded elementary factor of Cells.
Use Full output (2) for the sixth term, Cells (2)
for the other five and the currents, and (2) here
for the retained contact. Coefficients (2) and
Application §1 bound all multipliers. This proves
the first line of (3) including the sign of the
triple. In particular no far-support reduction
of the unmeasured gauge term is used.

By Parts (3) and Application §4,
$$
 \begin{aligned}
 \sum_{\substack{i=1,\ldots,6\\\mathrm{parts}}} e_N^i/q_N
       &=1-q_N^{-1},\\
 \sum_{\substack{i=1,\ldots,6\\\mathrm{parts}}}
                 (P_i+(e_N^i/q_N)J_N)
       &=r_NJ_N^\sharp-q_N^{-1}J_N,\\
 \nu\left(Z_N\sum_{\substack{i=1,\ldots,6\\\mathrm{parts}}} b_i\right)
       -\nu(Z_N(\mathcal E_1-\mathcal E_2))
       &=r_N\nu(J_N^\sharp).
 \end{aligned}                                                     \tag{5}
$$
The last line is exact at the cutoff by central
summation by parts in Rows (1), with both spin
signs at a seam. Thus the sum of the six measures
inside the first norm equals the measure inside
the second norm. This proves (3). Combining (2)
and the second line also gives
$$
 \boxed{\displaystyle
 \|q_N\{\nu(Z_N\mathcal E_2)+\nu(\mathcal Q)\}
                  -L-\nu(J_N)\|_{\rm TV}
     \le C_{t,d}\big(e^{-c y^{1/5}\log y}+M^{-1/20}\big).}         \tag{6}
$$
In particular the gauge equation has kept both
one-slot corrections, the derivative of the whole
draw law in its transposed action, and all
double-deletion terms of Application §4.

Apply any of the fixed retained polynomial lists
of Hybrid §4 to all terms of (2)–(6), with the same
scalar and field subtractions on each sublist.
Their operator norms on the whole output are bounded
at fixed $t,d$. For smooth joint profiles take the
absolutely summable tensor expansion there, increasing
the finite derivative order to absorb each factor's
norm. This proves the same estimates with constants
depending on the list, even on a coincidence of the
distinguished position with any number of retained
positions. The elementary comparison is in variation
on the moving graph. The error bounds use the cutoff
limit first at fixed $t,d$. They do not estimate $L$
uniformly in $t$, or identify the limit of its
coefficient at the original current normalization.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
