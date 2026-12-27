# Removing the gauge term by a single gluino contact in each breaking part

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **3f68a075aa5dadeddbc50ca90ef3c5e46a4ee26c**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Coefficients (1)–(6)](overlap_equation_coefficients_dec27.md)
  **0a46259bb8712ea3a6703948eb1bdb45b4abc0fb**.
* [Window (1)–(6)](overlap_equation_window_dec27.md)
  **68bcb84064acff90227f226287d6f6ce0a05efb7**.
* [Breaking (1)–(17)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Parts (1)–(5)](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Rows (1)–(4)](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Supercurrent (7)–(10)](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Deletions (1)–(4)](overlap_composite_contacts_dec25.md)
  **02e29204efe6f5ff3735143eb36d3046fb870056**.
* [Equations (2)–(4), (16)–(18a)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Null (14)–(21)](overlap_schedule_null_operators_dec26.md)
  **bd745e458279910f444eaa5ad59139a968b680b9**.
* [Products (3)–(8)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Rough (1)–(5)](overlap_channel_rough_dec27.md)
  **b6916fe451b79e9b3055ce184e9b7e9196dbba6a**.
* [Support (1)–(7)](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.
* [Weights (1)–(9)](overlap_regulator_weights_dec27.md)
  **56cc8e48f68d61a2cff39613d2a56eb4ef582ecc**.
* [Matrix (1)–(6)](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Current (1)–(5)](overlap_marginal_current_dec27.md)
  **ded8854379930864d38f6ac3f2b21acf75ce1a54**.
* [Output (1)–(5)](overlap_variation_output_dec27.md)
  **797288575d8246151fb0da4e30a300594f51e840**.
* [Incidence (1)–(6)](overlap_variation_incidence_dec27.md)
  **02ede945f88b2757c5fedf9d1f0454448adda994**.
* [Graph (1)–(3)](overlap_variation_graph_dec27.md)
  **ae47b6bfaefde288240025c3576c762f8f9ab318**.
* [Limits (1)–(8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Rank (5)–(7)](overlap_gluino_rank_dec27.md)
  **76b427dfbee7982027d47cee8a6b7d04c1da9512**.
* [Bare Ward (7)–(19)](ward20_current_and_defect.md)
  **b329e53892664337843c780a5750c964309e57af**.
* [Physical Ward (1)–(3)](overlap_original_current_ward_dec27.md)
  **5ebe06f7204ec638758fd011d6a364b08e2ecc68**.


## 1. The contact

Use the cutoffs of Coefficients. At fixed
period $d$ use the smooth lifted spin test
$f$, plus output, and the **full** gluino
and gauge rows $\mathcal E_1,\mathcal E_2$
of Rows. In particular put back both
charges in Supercurrent (9). The opposite
spin uses the reflected calculation. Write
$X$ for the centered letters, $D$ for the
half-overlap and $C$ for the charge matrix.
Let $h_N,t_N$ be the slot and link units,
$F$ the clover, $\gamma(F)$ its Clifford
contraction in Parts §1 and $P_+$ the plus
chiral projector. For an ordered word $U$
use the following single contact in the
centered **operator** convention of Deletions,
$$
 \begin{aligned}
  \delta_{\mathcal E_1(f)} U
    =\frac{2}{h_N t_N}
      \sum_{\substack{o\\\mathrm{sites}}}
      f(a_No)\,
      \gamma(F(o))\cdot
          \big[P_+(1-D)C^{-1}\partial U\big](o).
 \end{aligned}                                                     \tag{1}
$$
The dot uses the invariant adjoint metric.
The column $\partial U$ consists of left
deletions in the centered fermion coordinates.
Thus on $U=X_{i_1}\cdots X_{i_p}$ the entry
at $j$ removes each matching $i_l=j$ in
turn with sign $(-1)^{l-1}$. In field order
a single deletion relative to the equation
has the additional minus sign of Deletions
(1). Equivalently one may work throughout
in source order with even marked insertions
and convert once on the entire coefficient
as in Products §2.

Let $\omega_{d,N}$ use the original vacuum
division. At the level of integrated
coefficients write $\langle A\rangle_U=
\omega_{d,N}(A(f)U)$ for the row $A$,
with the test understood. Equation (1)
satisfies exactly
$$
       \langle\mathcal E_1\rangle_U
             =\omega_{d,N}(\delta_{\mathcal E_1(f)} U).            \tag{2}
$$
This is Deletions (1), prior even to
integrating links. It holds on every rank.
In particular it annihilates the empty
word in that equality. In the uncentered
Berezin variables $\lambda$, the corresponding
unsubtracted equation $2\gamma(F)\cdot
P_+D\lambda/(h_Nt_N)$ uses $-C^{-1}$
in place of $(1-D)C^{-1}$ in (1) by
Bare Ward (7). Converting the whole
polynomial requires the incident
centerings in Rows §1. Do not use the
uncentered kernel on a centered word.

Take $U=T u_Y$ as in Incidence (1).
Here $T=T_N(e^{O(\eta)})$ is the even
exponential of physical polynomial sources
$\eta$ with the Products and translation
subtractions, $u_Y$ the full centered
pullback of the observing coefficient
at level $s$ including its history and
the shared graph. In (2) the right side
is the sum
$$
 \omega_{d,N}\big((\delta_{\mathcal E_1(f)}T)u_Y\big)
                  +\mathcal I_N(\mathcal E_1(f),T;Y).
                                                                    \tag{3}
$$
The second term is
$\omega_{d,N}(T\,\delta_{\mathcal E_1(f)}u_Y)$.
The first cannot in general be recovered
from it. For a measurement without any
fermion slot the second is zero. No
secondary row, limit or normalization
of a pure gluino primary is used in (2).

This is a local contact prescription.
Indeed $T=\exp(\mathsf d+S)$ in Null §2,
with $S$ the even exponent of stencils.
Then $\delta_{\mathcal E_1(f)}T=
(\delta_{\mathcal E_1(f)}S)T$. For an
incident nonempty set $A$ of physical
positions of dimensions $\Delta_l$,
including $Z_N=k_1/(a_N\Lambda_N)$ of
Matrix, its weight in Null (14) is
$$
        W_A=\tfrac92+
         \sum_{\substack{l\in A\\\mathrm{fields}}}
                                      (\Delta_l-4).               \tag{4}
$$
In fact the per-root coefficient of
the stencil on $A$ with $k$ test derivatives
costs $C_\epsilon M_{0,N}^{W_A-9/2-k+\epsilon}$
by Products (6), where $M_{0,N}=a_0/a_N$.
By Breaking (12) the extra factor $Z_N$
costs $C_\epsilon M_{0,N}^{1/2+\epsilon}$.
Finite inverse slot and link units can
be taken within any further exponent loss.
The identity part in (1) identifies one
site and the other part joins the sites by
one chain of the block expansion in Breaking,
Lemma 1. Its absolute sum with the fixed
moments is finite. This gives
$C_\epsilon M_{0,N}^{W_A-4-k+\epsilon}$
after dividing the exponent losses. The
numerical terms are not differentiated.
This is the single-deletion case of Null,
Lemma 1, with all the profile displacements
of (14a) there. It needs no inverse on a
zero mode.

In particular terms of chain length larger
than $(1+\log M_{0,N})^2$ in the **contact**
can be discarded at cost $C_{s,d,I,P}
M_{0,N}^{-P}$ for every fixed $P$ on
the coefficient for a fixed list $I$.
For this estimate expand the finite
microscopic products and measured pullback
before testing. The fixed number of slots,
site counts, stencil and scalar coefficients
and column bounds cost a fixed power of
$M_{0,N}$ by Incidence §2, Graph and the
microscopic word estimate in Breaking,
Corollary 2. A deletion on the output has
one fewer such slot, with the same polynomial
bound on the remaining coefficients. Its
link dependence is bounded at fixed draws
and can be averaged with the shared law.
The remaining $C e^{-c(1+\log M_{0,N})^2}$
pays that power and any $P$. In the first
term of (3) the relative range in physical
units is consequently at most
$C_I a_N(1+\log M_{0,N})^2$ after this
truncation. On a measured column the
contact is local at its fine end. The
column itself can occupy its whole cell.

## 2. One common prescription

The following formulas specify the
counterterms also when no measured
history is read. They leave $T$ unchanged
on every sublist without the distinguished
row. Let $\mathcal B_N(A)$ be the completed
insertion of Rough §1 for the indicated
row $A$, with the test $f$ and complementary
coefficient $U$ of §1. Suppress the test
$Y$ in an equality of measures. Write
$C_N(A)=\mathcal B_N(A)-\langle A\rangle_U$
for its incident terms. The operation is
linear on the displayed rows. Use the
actual products of projected currents on
the positive derivative $\partial^c f$
of Matrix (4), and the small remainders
$\Delta_N^i$ of Parts (2). Let
$$
 \begin{aligned}
  R_N&=-Z_N(\mathcal E_1-q_N\mathcal E_2),\\
  \mathcal B_N(R_N)
    &=\mathcal B_N(J_N(\partial^c f))
       -\sum_{\substack{i=1,\ldots,6\\\mathrm{breaking\ parts}}}
            \mathcal B_N(Z_N\Delta_N^i)
       -\mathcal B_N\big(Z_N(\mathcal E_1^{(+)}
                                      -q_N\mathcal E_2^{(+)})\big).
 \end{aligned}                                                     \tag{5}
$$
Here $J_N$ is the conserved combination
of Matrix (1), in its units before the
constant physical conversion, and $q_N$
is the relative link coefficient of
Breaking (8). The last line uses the
two small charge-plus rows of Support §3
with their own completions. The superscript
$(+)$ denotes charge $+1$ for this output.
Removing all incident terms on the right
gives exactly $R_N$ by Parts (3). In
particular (5) fixes its incident terms
without using the completed gauge row.
Use the minus sign on the profile
derivative in $\operatorname{div}_N$
of Parts (1). Thus
$-Z_N\operatorname{div}_N(\hat u/k_1)
=J_N(\partial^c f)$.

For the gluino equation take
$\mathcal B_N(Z_N\mathcal E_1)=
q_N\mathcal B_N(Z_N\mathcal E_2)-\mathcal B_N(R_N)$.
For each $i$ put the following expression
in place of the uncompleted insertion
of $Z_N b_i$ with $b_i$ the original
breaking term of Rows, in centered order,
$$
 \boxed{\begin{aligned}
 &\langle Z_N b_i\rangle_U
     -\frac{e_N^i}{q_N}\,
          Z_N\omega_{d,N}(\delta_{\mathcal E_1(f)} U)\\
 &\qquad + C_N(Z_N b_i)
          -\frac{e_N^i}{q_N} C_N(Z_N\mathcal E_1).
 \end{aligned}}                                                    \tag{6}
$$
Here $e_N^i$ is the gauge coefficient of
Parts (2), $|q_N|\ge1/2$ at the cutoffs
in use. By Coefficients (2) the constant
in front of the normalized deletion is at
most $C S_N^{1/4}/\beta_N$ in modulus.
Only a gluino is deleted. In particular
there is **no change of a gauge link**
in the contact in (6).

For clarity, neither the computation of
(6) nor its bound requires the gauge
completion. Its second line equals
$$
 \begin{aligned}
   &C_N\big(Z_N\operatorname{div}_N(\kappa_N^i)\big)
     +C_N(Z_N\Delta_N^i)
     +C_N\big(Z_N(b_i^{(+)}-e_N^i\mathcal E_2^{(+)})\big)
     +\frac{e_N^i}{q_N}C_N(R_N).
 \end{aligned}                                                     \tag{7}
$$
Indeed insert the two definitions and
Parts (2). The incident terms on the
charge-minus gauge equation have
coefficients $e_N^i-(e_N^i/q_N)q_N=0$.
The remaining charge-plus insertions
in (7) are exactly those of Rows (3).
Every other incident term is fixed by
the current completions and Breaking (14),
(17) on the small remainders. Thus these
terms have the contact powers of Breaking
(15), with the ordinary derivative on
the physical profile for the currents
implemented by the stated finite
difference. This also specifies the
corrected numbers. On a purely polynomial
word every change from the original
insertion is incident on a nonempty
sublist. On the output the additional
change is precisely the second term
of (3) with the multiplier of (6).
No ratio involving a measured density
or a test of one particular state
appears.


## 3. Estimate and exact sum

Denote (6) by $\mathcal B'_N(Z_N b_i)$.
Using (2) and (5), **before** a norm,
gives
$$
 \begin{aligned}
 \mathcal B'_N(Z_N b_i)
   &=\mathcal B_N\big(Z_N\operatorname{div}_N(\kappa_N^i)\big)
          +\frac{e_N^i}{q_N}\mathcal B_N(R_N)\\
   &\quad+\mathcal B_N(Z_N\Delta_N^i)
      +\mathcal B_N\big(Z_N(b_i^{(+)}
                                 -e_N^i\mathcal E_2^{(+)})\big).
 \end{aligned}                                                     \tag{8}
$$
Both gluino charges are essential for (2).
For the last line use Support §§1, 3 and
Output (3)–(4). In (5) the same bounds
apply. Thus with the total variation
norm of Rough, at fixed $s,d$, for any
fixed list $I$ and bounded sets of
the corresponding joint test norms,
$$
 \begin{split}
 \big\|\mathcal B'_N(Z_N b_i)
   &-\mathcal B_N\big(Z_N\operatorname{div}_N(\kappa_N^i)\big)
    -\frac{e_N^i}{q_N}\mathcal B_N(J_N(\partial^c f))\big\|_{\rm TV}\\
   &\le C_{s,d,I}M_{0,N}^{-1/20}.
 \end{split}                                                       \tag{9}
$$
Use the Fourier argument of Output §2
for simultaneous profiles. The estimate
includes all the original sites in each
support and retains the two one-slot
terms and the three-letter term of
Supercurrent (9), (9a). For example the
gauge equation in the first equality of
(5) uses the differentiated ket and the
smooth weighted face. If transferred to
the other positions, its second derivative
acts with the cross term of Incidence
(2) and its link derivative with Graph
(1) on the entire conditional law.
The removal in (8) used neither positivity
of this row nor an estimate after deleting
those forces.

In particular with $\ell_N^i=k_1
\kappa_{N,2}^i/\hat u_2$ as in Weights,
$$
 \boxed{\displaystyle
 \big\|\mathcal B'_N(Z_N b_i)+
       \ell_N^i\mathcal B_N(J_N^\flat(\partial^c f))\big\|_{\rm TV}
     \le C_{s,d,I}\big(S_N^{1/4}/\beta_N+
                                  M_{0,N}^{-1/20}\big).}           \tag{10}
$$
Use Coefficients (2) and the two multipliers
of Window §2. Thus (6) has limit the
completed $-\ell^i J^\flat(\partial f)$,
first at the selected period then on the
specified local tests as that period goes
to infinity, by Weights (2) and Matrix (2).
The ordinary profile derivative in the
limit uses the Euclidean contraction in
Matrix and the test bound in Physical
Ward §3. For the collar $\ell^i=0$,
so its signed insertion tends to zero.
On the common failed part the same
prescription uses $e_N(G)$ of Support.
Indeed replace $b_i$ by its failed part
$G$ in (6) and use Rough (3) and its
proof. Equations (5) and Rough (1) give
$\|\mathcal B_N(Z_N\mathcal E_1)\|_{\rm TV}
\le C_{s,d,I}\exp(C S_N^{1/2})$. The
subtracted completed term costs at most
$C_{s,d,I}\exp(C S_N^{1/2}-2S_N^{2-\epsilon})$
for $0<\epsilon<1$. The same failed
estimate as in Rough (3) follows, leaving
(10) on the successful part with an
additional $C_{s,d,I,\epsilon}
e^{-S_N^{2-\epsilon}}$.

In the sum $b$ the identity is stronger.
Write $r_N=k_1/(\hat u_1-\hat u_2/2)$
as in Physical Ward. Since
$\sum_{\substack{i=1,\ldots,6\\\mathrm{breaking\ parts}}} e_N^i/q_N=1-1/q_N$, (5) and (8) give exactly
$$
 \boxed{\displaystyle
   \mathcal B'_N(Z_N b)=
     r_N\mathcal B_N(J_N^\sharp(\partial^c f))
         -q_N^{-1}\mathcal B_N(R_N).}                              \tag{11}
$$
To check the sign at the raw level, use
$Z_N O_1=-r_N J_N^\sharp(\partial^c f)$
after summation by parts. Then
$Z_N b-(1-1/q_N)Z_N\mathcal E_1=
-q_N^{-1}R_N-Z_N O_1$. For the completed
sum the same calculation holds because
(5) retained precisely the sum of the
individual small terms. In particular
(11) differs from the negative trace
projection by the bound in (10) with
$\ell_N^i$ replaced by one. The gamma
trace term survives. The same physical
constant of Physical Ward §3 can be
restored on every term.

In the unmodified Ward identity move
the **same** deletion of coefficient
$1-1/q_N$ from both the variation and
the breaking. At finite cutoff
$$
 Z_N(\delta_{\mathcal E_1}-\delta_{\mathcal E_2})
    -(1-1/q_N)Z_N\delta_{\mathcal E_1}
       =-q_N^{-1}\delta_{R_N}.
                                                                    \tag{12}
$$
Thus the gauge part has kept its original
coefficient. Give the right side its
incident terms $-q_N^{-1} C_N(R_N)$.
Its completed value is $-q_N^{-1}
\mathcal B_N(R_N)$ by the two equations
of motion. In subtracting the completed
variation from (11) one gets exactly
$r_N\mathcal B_N(J_N^\sharp(\partial^c f))$,
the positive derivative in Physical
Ward (1)–(2). Since $q_N\to1$ and (5)
has bounded completion, this has not
altered the physical normalization of
the limiting transformation.

One can use the coefficients of Window
(2) also in (6), replacing the multiplier
of the **entire** gluino completion.
The cost is bounded by Window (5) by
the bound following (10). Using the same
approximate coefficient on both appearances
in (6) matters. An error bound on the
coefficient times the raw deletion alone
would not follow.

Equations (6)–(12) are a signed
contact subtraction. They do not assert
that the insertion in Rough with its
original incident terms alone has this
limit, or that the isolated gluino
primary in Rank (5) has an absolute
calibration in units of $Z_N$. The
output estimate here uses the centered
coefficient and graph domain of Output.
A comparison with additional elementary
rows at a microscopic start requires
a separate argument.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
