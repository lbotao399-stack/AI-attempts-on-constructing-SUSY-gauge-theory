# A nonvanishing cubic coefficient row and its separation from index zero

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This concerns the **microscopic**
unit-index part of one block of current measurements in the
massless AP theory. Keep the radial flux and the centered-letter
conventions of [Cubic sector (1)–(2)](cubic-sector.md).
The bound is on the coefficient row before division by the
equation space. The current reading of the cubic is a separate
quantity. For the opposite chirality change all axial signs.

## 1. Factorization with exterior insertions

Fix one radial center profile $f$ and the same radial shell
for all columns. Keep the exact lattice symmetry group of
proper signed permutations with spin lifts, denoted by $G$,
working in the chart about the origin. Write $E$ for the
two-component current parameter. Use the entire space
$\mathcal V$ of odd reading coordinates through $11/2$
with profile derivatives, of charge one modulo four.
Use a common eligible reference $r$ in reading units as
in [Products (1)–(3)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md).
In this note $r$ is a level. The finite input space is
\[
                        D=(E\otimes\mathcal V)^G .
\]
Thus the invariant projection acts jointly on the current
parameter and the interior, before inserting exterior probes.
The fields have not been divided by any equations. Use a
fixed orthonormal basis of $D$ for a fixed Hermitian metric.
It suffices to use the complex linear proper group.

Let $W_a$ be any finite list of exterior words with centered
total integer charge zero, away from the shell and the interior.
An empty row is allowed. All operators including their link
coefficients can be gauge dependent. Take finite bare stencil
lifts, disjoint across the buffer. The words $W_a$ need not be
rotation invariant. Use the **same** current and interior
profiles for all $a$. Denote the full measured matrix by $J_N$,
its $\nu=0$ part by $B_N$, and by $L_N$ the column of
$\nu=-4$ readings of
\[
       \tfrac12\sum_{i,o} f(a o)\, J_i x_{2,i}(o)
\]
beside the $W_a$ in this order, with the unweighted stencil
of [Cubic link §1](cubic-link.md). All are divided by the
original vacuum. Then
\[
                    J_N=B_N+L_N c_N                              \tag{1}
\]
with a single numerical row $c_N$ on $D$. This is valid at
every common regulator where the lifts are defined.

Indeed the negative one-gluino current gives integer
charge $-1$. The possible interior charges are $+1$ and
$-3$. Keep all contacts **inside** each word under
[Signed charge (1)](signed-charge.md). The three regions
have no crossed contact. On the $-3$ part there is no
room for a curvature, and there are just three negative
slots, possibly with one derivative. Since the input tensor
is invariant, the calculation of Cubic sector (3) applies
to its **coefficients**. It removes the undifferentiated
and profile-derivative possibilities and keeps the unique
invariant differentiated-slot tensor. This is equality
before multiplying by $W_a$. It would be invalid to use
the invariance of a vacuum reading to average only the
interior in the presence of arbitrary spectators. A centered
cubic here uses the same internal contact convention as the
original stencil. The epsilon in color also kills an internal
deletion between the undifferentiated slots. For a one-link
difference there is no deletion to the neighboring slot.
For nonempty exteriors use the full centered products in
both sectors, even when more than four slots are present.
For a spectator of centered charge $4k$ the identical
proof gives sectors $4k$ and $4(k-1)$ in place of $0,-4$.

## 2. The size of the row on the actual history

Write $M=a_r/a_N$ with the reference fixed. Under the single
field estimates and delay choices of
[Columns (4)–(10)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md)
and [Charge scales §2](charge-scales.md),
\[
           c_N|_{D_{\le9/2}}=0,\qquad
                 \boxed{\ \|c_N\|=M^{3/2+o(1)}.\ }                  \tag{2}
\]
The meaning is upper and lower bounds with every fixed
power slack, uniformly in the admitted histories.
This uses no summability hypothesis on integer-charge
mixing along the trajectory.

In fact at the bare end in dimensionless column coordinates
there is one fixed nonzero row $e$ picking out the invariant
three-negative tensor with the derivative on a letter. It
factors through the top quotient of $D$ by $D_{\le9/2}$.
With $T_N$ the induced top block of
$1\otimes\mathcal L_{N,r}$,
\[
                  c_N=a_r^4 h_N^{-3}\, e\,T_N\,\mathrm{pr}_{\rm top}.
                                                                    \tag{3}
\]
Here $e$ includes the fixed sign, slot phase, basis and
factor of two relative to the definition of $L_N$.
Profile derivative units can be kept throughout as in
Columns (6). They do not enter $e$.

To verify the bare assertion use
[Fields (3)–(5)](../overlap_adjoint_20261205/overlap_fields_all_dimensions_dec25.md)
and [Charge equivariance, Lemmas 2–4](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md).
On a raw lift of weight $11/2$ the lower readings vanish.
In the top reading the projection of polynomial spinors
therefore reduces to their indicated chirality components
by Lemma 2(c) and its proof. With three slots the only stencil
type at this weight has a single centered difference on one
slot. At identity links a centered difference of a linear
polynomial is its exact derivative, and the constant tests
on the other two slots are arbitrary. Thus the invariant
three-negative stencil maps to the corresponding invariant
jet with the nonzero factor $h_N^3$ in unweighted slot
units, up to a fixed coordinate conversion. Its nonzero
jet can also be seen by taking three distinct colors and
the symmetric derivative in [Three spinors §1](three-spinors.md).
No one-slot stencil can change this three-slot reading.
Terms with three slots of other chirality are separated
by the arbitrary chiral tests. The coefficient of this
invariant cannot be altered by a different right inverse
within the stated stencil family. A bare profile derivative
multiplying a lower stencil cannot yield this invariant by
Cubic sector (3). This proves the assertion even when the
choice of lifts is only known to preserve charge modulo four.

The scalar for the odd interior vanishes. The zero-derivative
site coefficient is $a_r^4\mathcal L_{N,r}$ by
[Equations (13)](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md)
in these reading coordinates. The matrices preserve the
filtration including profile degrees, commute with the
group and preserve charge modulo four. Thus $T_N$ is an
isomorphism on the invariant top block. By the column
factorization in Charge scales **before** taking any field
quotient, the top block of the inverse is
$M^{4-11/2}$ times a matrix of subpower norm and subpower
inverse norm. Equivalently
\[
             \|T_N\|\le M^{3/2+o(1)},\qquad
             \|T_N^{-1}\|\le M^{-3/2+o(1)} .
\]
These are the product bounds on the finite history itself,
with no short-distance operator limit at the bare endpoint.
Use $\|e\|\le\|eT_N\|\,\|T_N^{-1}\|$ in (3) and
$h_N^{\pm1}=M^{o(1)}$ by the delays. This proves (2).
A lower bound for an individual prescribed physical column
does not follow from the row norm.

## 3. An extraction from zero index and a test of mixing

Let $v_N=c_N^*/\|c_N\|$, $P_N=v_Nv_N^*$ on the fixed input
metric. The following identities use actual measurements:
\[
 \begin{split}
     J_N(1-P_N)&=B_N(1-P_N),\\
     L_N&=(J_N-B_N)v_N/\|c_N\| .                                  \tag{4}
 \end{split}
\]
The first holds even if $J_N$ and $B_N$ have different ranks.
For any predicted full matrix $J$ define
$\widehat L_N=(J-B_N)v_N/\|c_N\|$. For an error $\varepsilon$
in the full matrix and $\varepsilon_0$ in the zero-sector one,
\[
    \|\widehat L_N-L_N\|
        \le(\varepsilon+\varepsilon_0)/\|c_N\|,\qquad
    \|(\widehat L_N-L_N)c_N\|\le\varepsilon+\varepsilon_0.           \tag{5}
\]
This is just contraction by a unit vector. All coefficient
data must use the same finite field transport. In particular
errors in $c_N$ are not included in (5).

For the empty exterior $J=0$ by the limiting vacuum flux
identity on the centered AP fields, in the hypotheses of
[Reconstruction (1)](reduction.md). The norm of the finite
row $J_N$ tends to zero in the ordered limits, including
on the field equations since the shell is separated.
The input space is fixed and finite dimensional. Therefore
for every $\epsilon>0$,
\[
   \lim_d\limsup_N M^{3/2-\epsilon}
          \left|L_N+B_N v_N/\|c_N\|\right|=0,\qquad
   \lim_d\limsup_N\|B_N(1-P_N)\|=0 .                                \tag{6}
\]
This predicts the **bare unit-sector cubic flux** to absolute
accuracy from the zero-index measurements, in the given
joint selection. For the first conclusion one needs only
boundedness of the full row at each selected period for
sufficiently large depth, using (2) with slack below
$\epsilon$. The second uses the zero vacuum flux in the
final limit. No separate boundedness of $B_N$ and $L_N c_N$
is asserted. For any uniformly bounded combination of
columns, including moving combinations, the error on
the entire restored sector in (6) goes to zero by (5).
In the vacuum experiment $L_N$ includes
$g_{\rm bare}^2 s_f D_N+E_N$ of Cubic sector (4),
including the density term. In particular the prediction
does not identify the local quartic alone with the flux.

For nonempty exteriors (5) still applies when the full
matrix has a known Ward value. A zero-index calculation
alone would miss one possible input direction. If ordinary
field subtraction is made by a matrix $R_N$ acting from
the left, the extra matrix is $(R_N L_N)c_N$. The
bounds after subtraction must include $\|R_N\|$ or a
separate bound on the subtracted column. A fit in which
$R_N$ itself changes upon deleting sectors has a further
difference term as in [Signed charge §2](signed-charge.md).

## 4. Does it descend to the physical probes?

Here is a quantitative criterion which permits changing
representatives by exact moving nulls. Let $\mathcal K_N$
be the invariant part of the equation space (12) of
Equations tensored with $E$, and use its orthogonal
projector $\Pi_N$. One can also include the lower space
when testing a top quotient if the intended quotient
removes it. Work on a joint selection with converging
projections. Set
\[
        \rho_N=\|\Pi_N v_N\|,\qquad 0\le\rho_N\le1 .
\]
If $\rho_N>0$, the least norm of a null correction
eliminating the signed cubic on $u$ is
\[
            |v_N^*u|/\rho_N,\qquad
     \Delta u=-\Pi_N v_N\, (v_N^*u)/\rho_N^2 .                       \tag{7}
\]
Indeed it solves $v_N^*(u+\Delta u)=0$, and Cauchy–Schwarz
on $\mathcal K_N$ proves optimality. If $\rho_N=0$,
the condition is simply $v_N^*u=0$. A positive lower
bound on $\rho_N$ would allow simultaneous removal on
all bounded input columns with bounded changes. Under
the moving-null estimates of Equations such changes leave
the limiting separated **full** measurements unchanged.
Deleting a divergent multiple of a null vector without
an estimate is not justified.

If $\rho_N\to0$, any joint limit of $v_N$ defines a norm-one
covector on the orthogonal realization of the physical
quotient. Indeed the limit is a unit vector orthogonal to
the limiting kernel. For bounded representatives the
normalized coefficients of two lifts differing by moving
nulls then differ by $o(1)$. This assertion concerns
$c_N/\|c_N\|$. It is not an $o(1)$ estimate after
multiplication by $\|c_N\| L_N$. To determine the
restriction to any proposed set of physical columns
$U_N$ one must still read $v_N^*U_N$. In particular
hypercubic invariance by itself does not select an
irreducible continuum spinor. This is why (2) is stated
on the entire invariant input and (6) on the vacuum
measurement. The value of the separated scalar (4) of
[Bare calibration](bare-calibration.md) remains independent
data for the common subtraction.

[Exact tests](test_np_cubic_row.py) include drifting
coefficient directions, nearly singular equation
projections, a vanishing selected column and changes of
ordinary-field rows.
