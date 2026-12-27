# Absolute current coefficients from two enclosing surfaces

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **b08e9fc95c559b3cebf4e21390c6cc5df74c95af**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

The bare coefficient question was also raised in
[PR 1042](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1042).
The proof here uses the two incidences on one fitted history.
There is no comparison of two cutoff histories.

* [Enclosure (1)–(10)](overlap_absolute_enclosure_dec27.md)
  **b4239dd7c218e74b7089b2e4cbd1232c3a1701a9**.
* [Contact (1)–(3)](overlap_regulator_contact_dec27.md)
  **0ffe727ea77ee197c1e3dd19444332640ebde5b7**.
* [Trace (1)–(6)](overlap_regulator_trace_dec27.md)
  **ddbd7eeca8e73e6c5bfd441a3d6dbb4200ff4f2b**.
* [Matrix (1)–(2)](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Parts (1)–(5)](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Breaking (8)–(14)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Coefficients (1)–(2)](overlap_equation_coefficients_dec27.md)
  **0a46259bb8712ea3a6703948eb1bdb45b4abc0fb**.
* [Rank §4](overlap_physical_current_rank_dec26.md)
  **680870b84f434651c43bf73965bf221847f8dded**.
* [Witness (15)–(22)](overlap_running_witness_dec25.md)
  **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**.
* [Line (3)–(5)](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Normalization (1)–(5)](overlap_physical_current_normalization_dec26.md)
  **fde0603d4a872a79d59330396ea202445539385f**.
* [Pair Theorem 4, §5](overlap_schedule_pair_contact_dec27.md)
  **4dbf7a9d6d18680eb6120b44600230a80212d871**.
* [Matching (1)–(7)](overlap_current_comparison_matching_dec26.md)
  **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**.
* [Selection (1)–(3)](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.
* [Limits (1), (8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.


## 1. Absolute coefficients

Use the increasing schedule of
Coefficients (1) and the common fit,
almost-every-coupling and zero-energy
selections of Selection. Take $N$ to
infinity at each fixed selected
period $d$, then the periods to
infinity. Write $a_N$ for the
microscopic spacing and $h_N,t_N$
for the slot and connection weights.
Write $\beta_N$ for the common
inverse coupling before the collar
shift, and $g_0^2$ for the bare
coupling squared. Thus $\beta_N\to
\infty$ and $\beta_N g_0^2\to4$
by Trace §1, since the collar
slope is fixed.

Use the conserved combination
$J_N$ of Matrix (1), with positive
$k_1$, current scale $a_N\Lambda_N$
and coefficients $\hat u_1,\hat u_2$
of Breaking (8). Thus
$$
          Z_N=\frac{k_1}{a_N\Lambda_N},\qquad
          J_N=\frac{\hat u_1 S+\hat u_2 T}{a_N\Lambda_N}
$$
in the smearing of Parts (1) on the
two clover currents $S,T$. Use the
conjugate coefficients on the reflected
current $\bar J_N$ as in Trace §2.

Let $\kappa$ in this note be the
constant of **Pair, Theorem 4**, taking
the reflected limit of Matrix to the
transported older current, and $\bar\kappa$
the conjugate constant taking the
opposite limit to its older image.
Use the translation coefficient $a>0$
of Line (4) for precisely this older
pair. The conversion to the physical
current of Line (5) therefore has
modulus $|\kappa|/\sqrt a$. The letter
$a$ without a subscript is used only
for the translation coefficient.

**Theorem.** On this trajectory
$$
 \boxed{\displaystyle
   \lim_d\lim_N
       \frac{4 a_N g_0^2 Z_N^2}{h_N^2t_N^2}
          =\frac{a}{|\kappa|^2}>0 .}                              \tag{1}
$$
In particular
$$
 \boxed{\begin{aligned}
  \lim_d\lim_N\frac{|\kappa|}{\sqrt a}
       \frac{\sqrt{a_N}Z_N}{h_Nt_N\sqrt{\beta_N}}
      &=\frac14,\\
  \lim_d\lim_N\frac{|\kappa|}{\sqrt a}
       \sqrt{\beta_N}\frac{\sqrt{a_N}Z_N\,q_N g_0^2}{h_Nt_N}
      &=1 ,
 \end{aligned}}                                                     \tag{2}
$$
where $q_N$ is the link coefficient
of Breaking (8). The second equality
holds also with $q_N$ replaced by
one. For some $0<c<C<\infty$ and
all sufficiently large selected $d$,
then all $N\ge N_0(d)$,
$$
  c\le
   \frac{\sqrt{a_N}Z_N}{h_Nt_N\sqrt{\beta_N}}
     \le C,\qquad
  c\le
   \sqrt{\beta_N}\frac{\sqrt{a_N}Z_N g_0^2}{h_Nt_N}
     \le C.                                                        \tag{3}
$$
These formulas fix the modulus. The
current phase is the one inherited
from Line.

## 2. The two surfaces on the same microscopic product

Take the positive mass bilinear
$\mathsf M_+=X^T C P_+X/2$ of Contact,
where $X$ is the centered gluino,
$P_+$ the plus projector and $C$ the
spin charge matrix. Brackets on it
use the unweighted site sum as in
Contact (2). Let $g$ be a smooth
compact scalar test. Take smooth
cutoffs $f_2,f,f_1$ equal to one near
the supports of $g,f_2,f$ respectively.
Use one separated charge-two bilinear
$W$ off $f_1$ as in Rank §4. Keep the
positive margins and the spin lifts on
this chart. Use the original normalized
functional $\omega_{d,N}$ with field
order. For the physical central derivative
$\partial^c$ in Parts, write the fluxes
with the Euclidean contraction and the
fixed components $\alpha,\dot\alpha$
of Enclosure. Consider
$$
 \begin{split}
 A_{d,N}=\omega_{d,N}\Big(&
       [\bar J_N(\partial^c f_1)
         -\bar J_N(\partial^c f_2)]\,
       J_N(\partial^c f)
               \frac{a_N}{\beta_N}\mathsf M_+[g]\ W\Big),\\
 D_{d,N}=-t^\rho_{\alpha\dot\alpha}
       &\omega_{d,N}\Big(
               \frac{a_N}{\beta_N}\mathsf M_+[\partial_\rho g]\ W\Big),
        \qquad t^\rho_{\alpha\dot\alpha}
                    =(\gamma^\rho C^{-1})_{\alpha\dot\alpha}.
 \end{split}                                                       \tag{4}
$$
Here $\gamma^\rho$ are the Euclidean
Clifford matrices. Every factor in
each summand has separated support
for all sufficiently large cutoffs.
There are no product subtractions in
these two tests.

In the first term of $A_{d,N}$ apply
Contact (3) and Trace (5) with
$\bar J_N(\partial^c f_1)$ in the
spectator group. Moving this current
to the right gives a minus sign and
restoring it past the odd output
gives a second minus sign. In the
second term use the reflected version
of Contact (3) with $J_N(\partial^c f)$
in the spectator group. Its leading
coefficient on $\mathsf M_+$ is
**zero** by the reflected Kronecker
factor there. In both terms the
exterior currents are bounded
reference vectors by Matrix (1),
with separated profiles converging
in every fixed smooth norm.
The coefficient $Z_N/\beta_N$ on
the odd output makes a bounded
reference vector by Enclosure (9),
also for its reflection. Thus every
relative $o(1)$ in the first action
gives an additive $o(1)$ in (4).
These uses with moving coefficients
follow by expansion in the fixed
reference bases and the uniform
profile bounds of Limits (1) and
Breaking (14). In particular the
$O(a_N^2)$ central profile difference
in any fixed such norm is harmless.

Writing $[Y_\alpha](g)$ for the
clover times plus gluino with the
factor $a_N/(h_Nt_N)$ of Enclosure,
the result is
$$
 A_{d,N}=
   2\frac{Z_N}{\beta_N}
       \omega_{d,N}\big(\bar J_N(\partial^c f_1)
                               [Y_\alpha](g)\,W\big)+o(1).
$$
The plus two is the product of the
minus sign on the first equation
in Enclosure (2) and the minus two
in Contact (3). Now apply Enclosure
(1) with $f_1$ on the outside. This
gives exactly
$$
 A_{d,N}=
     \frac{4a_N g_0^2 Z_N^2}{h_N^2t_N^2}
           \left(\bar q_N D_{d,N}+o(1)\right)+o(1).                \tag{5}
$$
The second factor two here is from
the affine clover response. No bound
on the coefficient in (1) has entered.

## 3. A nonzero test and division

The two entries of (4) have limits
first at each sufficiently large
selected period, then along the
periods, by Trace (4), Matrix (2),
Matching and Limits (8). Write these
as $A_d,D_d$ and then $A,D$.
The limiting mass vector is nonzero
by Trace (4) and Witness. Rank §4
gives an invertible matrix on the
eight derivatives of the charged
bilinears using one distant bilinear
in each test. In particular it
detects a derivative of this mass
vector. The four matrices $t^\rho$
are linearly independent, so some
pair of components and one such
test have $D\ne0$. Fix them. The
smooth supports in Rank allow the
three cutoffs above to be placed in
the margins.

Pair, Theorem 4, with the old
normalization of its §1 and reflection,
takes these unscaled current limits
to the two older images. On the
separated tests (4) only the
singleton maps occur. Line (4)–(5)
or Normalization (1) therefore gives
$$
              \frac{|\kappa|^2}{a}\,A=D .                         \tag{6}
$$
This uses the actual limiting mass
vector, a linear combination of the
two charged bilinears there. Its
field-order coefficient occurs in
both entries of (4) with the same
sign. Equation (6) also shows that
rescaling the older current changes
$a$ and $|\kappa|^2$ by the same
factor.

Since $D\ne0$, for all sufficiently
large selected periods $|D_d|>|D|/2$.
At each such period the denominator
in parentheses in (5) tends to $D_d$
by Coefficients (2). Subtract the
last additive error and divide.
Thus the **inner** limit of the
coefficient in (1) exists and equals
$A_d/D_d$. It is real nonnegative
as a limit of the displayed positive
numbers. By (6) it tends to
$a/|\kappa|^2>0$. This proves (1)
and bounds that coefficient above
and below at the stated onsets.

Finally the left side of (1) before
the limits equals
$$
     4(\beta_Ng_0^2)
       \left(\frac{\sqrt{a_N}Z_N}
                    {h_Nt_N\sqrt{\beta_N}}\right)^2 .
$$
Take the positive square root, then
multiply by $\beta_Ng_0^2$ and by
$q_N\to1$ for the second line of
(2). This proves (2)–(3). With the
additional marked hypotheses of Trace
(1), multiplication by the trace
coefficient gives also
$$
  \lim_d\lim_N\frac{|\kappa|}{\sqrt a}
      \frac{\sqrt{a_N\beta_N}}{h_N t_N}\,
        \frac{|\hat u_2|}{a_N\Lambda_N}
     =\frac14\,\frac{3}{2\pi^2}
     =\frac{3}{8\pi^2}.                                            \tag{7}
$$

Signed by OpenAI Codex GPT-6 /root under Li Botao.
