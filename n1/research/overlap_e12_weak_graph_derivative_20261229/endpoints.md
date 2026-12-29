# Two endpoint tests in the actual massless measure

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c61be61274d3a306270afff7885927eed52dfb31).

Use [Weak action §§1–2](weak.md), with no retained slots,
no physical insertions and the actual normalized vacuum.
Keep all measured arguments unconditioned except for one
or two indicated open products. Work in field order.
These examples test the removal and the interpretation
of a derivative of a repeated observation.

## 1. A fine row at the start

Take a straight product $w$ of fixed positive ternary
length, from $x$ along direction $\mu$ to $z$ in one
fundamental box with distinct ends. Matrices act on
columns at $z$ to give columns at $x$. Use generators
$T_j=-i\sigma_j/2$ in the fundamental and write $X_j$
for insertion on the left. The observed $w$ by itself has
**exact** Haar law by a gauge rotation at $x$ and the
original unit vacuum. Take an allowed commuting test with
constant chiral value on a neighborhood of the segment,
with the required smooth lift elsewhere. For its velocity
at the initial site put $u=f(x)\gamma_\mu$,
$f=\epsilon^TC$, as in
[Finite (1)–(3)](../overlap_adjoint_20261205/full_amputated_susy_contacts_dec07.md).
Pick a spin row $b$ of the same input chirality as $u$
such that $uC^{-1}b^T=c\ne0$. This is possible by
nondegeneracy on that block. Use the admissible one-cell
noiseless ordinary row
$$
                  P=\sqrt a\, b\lambda^j(x).
$$
One deterministic weight of norm one at side one is
enough. This is a test in the square budget at fixed
degree. It need not have a nonzero continuum norm.

Only the **first traversal at its initial endpoint**
contributes to the velocity reading with $P$, including
when one differentiates all links and takes both endpoints.
Indeed the equal-chirality field-order two-row integral is
$-C^{-1}$ times the vacuum on the same site and color,
zero at all other sites and colors. This is the undivided
identity of [Chiral contact](../overlap_adjoint_20261205/chiral_supercurrent_contact.md)
from the [axial source law](../overlap_adjoint_20261205/onsite_axial_sources.md)
and [untwisted index](../overlap_adjoint_20261205/nonabelian_center_index.md).
It keeps all rank strata. In particular one can include
any bounded gauge spectator. The segment has only one
occurrence of $x$. The initial velocity is already in
the left frame. With $d_N=g\sqrt a Z_N/(h_Nt_N)$,
the signed result on a smooth test $Y$ is therefore
$$
                  -\frac{d_Ng}{2}c\int X_jY(w)\,dw.                \tag{1}
$$
Here $dw$ is probability Haar. Thus the pre-gradient
measure has norm $|d_Ng c|/2$, while this transposed
term alone is zero by invariance. The next example
prevents the same simplification.

## 2. A measured connector with nonzero derivative

Choose the original cells so $x$ is a root at fine side
$3h$, $z=x+h e_\mu$ in fine coordinates is a child
root at side $h$, and $ah$ is the fixed width above.
Take the word $E_b Y_r P$, where now the indices $b,r$
on these two labels denote colors. Take a noiseless
equation at the child and a noiseless ordinary at its
parent, with constant spin rows $l,m$ of the **other**
input chirality and $lC^{-1}m^T=1$. A fixed rescaling
can be made in the final test. At every site of the
child cell the shared descent cancels. The first part
of the descent from the parent root runs along our
straight link product, since that child differs in
one digit only. Consequently the ordered source entry
is exactly
$$
          h^4 h^{-2}(3h)^{-2}
                 (\operatorname{Ad}w)_{rb}
                   = R_{rb}(w)/9.                                 \tag{2}
$$
This is [Table §1](../overlap_adjoint_20261205/overlap_joint_schedule_table_dec26.md)
with coefficients of [Profiles (2)](../overlap_adjoint_20261205/overlap_division_profiles_dec24.md).
The equation cannot hit $P$ as its cell excludes $x$,
and it cannot hit the velocity by chirality. In (1) of
Weak action the translated equation can therefore occur
only through this mixed contraction. There is no
additional ordinary pair, birth or output. Moving
the second tag past the first odd field gives **minus**
(2) in field order. With the velocity on the left it
passes the two positions with even total sign. Hence
the transposed action has value
$$
 \frac{d_Ng c}{18}\int R_{rb}\,X_jY\,dw
      =-\frac{d_Ng c}{18}\int (X_jR_{rb})Y\,dw.                    \tag{3}
$$
No derivative of the connector in the elementary row
was included in the mark. Its derivative in the second
integral comes from transposition.

Choose $r\ne j$. Then $X_jR_{rb}$ is a signed entry
of another row of $R$ since $[T_j,T_k]=\sum_l
\epsilon_{jkl}T_l$. Take $Y=X_jR_{rb}$, of supremum
norm one. Its squared Haar integral is $1/3$ by row
symmetry and orthogonality. In particular (3) has
modulus $|d_N g c|/54$. With the bounds of
[Compensation §2](../overlap_adjoint_20261205/overlap_equation_compensation_dec29.md)
and [Transport (3)](../overlap_adjoint_20261205/overlap_marked_transport_dec29.md)
this gives order $y^{-1/2}$ above and below for this
test. In this square-budget class one cannot improve
(3) of Weak action to $o(y^{-1/2})$. There is room
between this example and the proved upper bound.

## 3. A singular removed term

Replace the last ordinary $P$ by the side-one equation
$P_D=a^{-1/2} b(D\lambda)^j(x)$, using the original
spin row $b$ of §1. Include it and the equation of §2
in the **single corrected square**. After translating,
$P_D$ cannot hit $Y_r$ by chirality. Thus the retained
part vanishes exactly, and the entire raw reading must
use the hit of $P_D$ on the velocity. At the initial
endpoint the field-order mixed entry for the velocity
followed by $P_D$ is $-d_N g c/(2a)$, directly from
$s=-C^{-1}F^T\xi$ and the negative second term in (1)
of Weak action. Equivalently it is the mixed rule with
the two distinct odd positions exchanged, using
$bC^{-1}u^T=-c$. The other equation supplies (2) with
its field sign as before. For $Y=X_jR_{rb}$ the raw
answer is consequently
$$
                         -\frac{d_Ng c}{54a}.                      \tag{4}
$$
This tests both the sign and the order of the
subtraction against an actual bounded observation.
Replacing the complementary equation and ordinary by
their separately integrated numbers would lose (4).

## 4. Two readings of the same product

Return to (1), present the same $w$ twice, and ask
for a partial variation of just the first copy, the
second frozen. Set $\ell(U)=-2\operatorname{tr}(T_j U)$.
It is real on $SU(2)$, vanishes at $1$, and has derivative
one there along $T_j$. For positive integers $n$ take
$$
                Y_n(w_1,w_2)=\sin(n\ell(w_1 w_2^{-1})).
$$
These tests are smooth of norm at most one and vanish
on the diagonal. Their first partial derivative there
in the indicated direction is $n$, and the second is
$-n$. The first-copy action would therefore have
modulus $n|d_Ng c|/2$ at any fixed cutoff, by the same
calculation as (1). No finite variation measure on
the pair of arguments can give this action, even if
one does not demand support on the diagonal. It does
not descend to functions on the observed graph.
The true joint derivative is zero on every one of
these tests, already at finite cutoff.
[Endpoint.lean](Endpoint.lean) proves the scalar prices
and this unboundedness implication from the partial values.

This obstruction concerns separate copies of the same
observed coordinate. It permits marking an actual
elementary transporter with the graph coefficient
held fixed and also permits (2) of Weak action on a
joint Borel coefficient. The latter is why one resolves
all copies and takes their joint derivative first.
