# Finite depth for the counterterms in physical units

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
* [Common (1)–(4)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Breaking (1)–(17)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Parts (1)–(5)](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Series (6)–(7)](overlap_regulator_series_dec27.md)
  **846a39c71e69c3248e3d7b912c5f57b4b6e2c7f9**.
* [Transport (1)–(2)](overlap_channel_transport_dec27.md)
  **02fd3ce9e20f27a6548e8d090100dced22ef2bc2**.
* [Rough (1)–(5)](overlap_channel_rough_dec27.md)
  **b6916fe451b79e9b3055ce184e9b7e9196dbba6a**.
* [Support (1)–(7)](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.
* [Weights (1)–(9)](overlap_regulator_weights_dec27.md)
  **56cc8e48f68d61a2cff39613d2a56eb4ef582ecc**.
* [Matrix (1)–(6)](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Trace (1)–(2)](overlap_regulator_trace_dec27.md)
  **ddbd7eeca8e73e6c5bfd441a3d6dbb4200ff4f2b**.
* [Output (1)–(5)](overlap_variation_output_dec27.md)
  **797288575d8246151fb0da4e30a300594f51e840**.
* [Limits (1)–(8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.


## 1. A finite calculation on the actual measure

Take Coefficients (1), with spacing $a_s$,
$M_{l,s}=a_l/a_s$, common last ratio $L$
and depth $N$. Write $r=N-m_*$, so
$$
  M_{0,N}^{1/3}/L\le M_{r,N}\le M_{0,N}^{1/3},
       \qquad a_r\le a_0 M_{0,N}^{-2/3}.                           \tag{1}
$$
Use the fitted unmarked parameters of
Common with their actual dependence on
cutoff and period. On the last $m_*$
steps from the bare end, integrate the
charge $-1$ part of each of the six rows
$b_i$, with the full step, including the
failed inputs. Use the same linear placements
as in Coefficients. Let $c^i_{r,N}$ be
its unsubtracted five readings at $r$.
For a superscript $[r]$ on a coefficient
use the following calculation in place
of the full ascent to the bare level,
$$
   (w^i)^{[r]}=(\mathcal M_r\cdots\mathcal M_{N-1})^{-1}
                        c^i_{r,N},                                 \tag{2}
$$
where the matrices are those of Breaking (4).
Calculate the vector of the gauge equation
$\mathcal E_2^{(-)}$ by the last identity
of Coefficients §4 with these six inputs.
Compute $(e_N^i)^{[r]},(\kappa_N^i)^{[r]}$
by the same division and subtraction there.
Obtain $q_N^{[r]},(\hat u/k_1)^{[r]}$ by
Parts (3). Thus all sum identities hold
exactly with this prescription.

**Claim.** For each of these quantities $v$,
uniformly in the period,
$$
          |v^{[r]}-v|\le C M_{0,N}^{-1/4}.                         \tag{3}
$$
The calculation needs only the unmarked
data and integrations from $N$ through $r$.
It is a bound on the integration depths
needed for the coefficients of the local
stencils. The unmarked fit, the physical
normalization and the contact prescription
are retained. In particular (1) is not a
finite-range assertion on the unmarked
kernels.

**Proof.** In Breaking (7) let $c_l$ be
the reading at level $l$, $Q_l$ the
difference from its column, and $z_l$
the regenerated reading. The recursion
$c_l=\mathcal M_l c_{l+1}+z_l$ gives (2)
as the bare reading plus just the terms
of (7) with $r\le l<N$, as in Series (6).
There is no $L^4$ outside these matrices,
since they already include the child sum.

For the remaining terms use Breaking (10)
directly on the actual row and (6) there
on each inverse. The error is bounded by
$$
 C_{J_N}\!\sum_{\substack{0\le l<r\\\mathrm{lower\ levels}}}
       \prod_{\substack{l<k\le N\\\mathrm{steps}}}
                          (4 C_{J_k}/L_k)
 \le C_{J_N} M_{r,N}^{-9/10}
                  \sum_{\substack{n\ge1\\\mathrm{lower\ steps}}}
                             3^{-n}.
$$
Indeed the pre-ratio choice of Breaking
(1) gives $4 C_{J_k}/L_k\le L_k^{-9/10}$
and at most $1/3$ with the chosen ratios.
In this argument it is the **ordinary**
unread recursion that is iterated, without
the comparison or the inhomogeneity of
Coefficients (4). The latter was needed
to bound the coefficient itself. By (1)
the displayed estimate costs at most
$C_{J_N} L^{9/10}M_{0,N}^{-3/10}$.
The first two factors together are at
most $C M_{0,N}^{1/20}$ by the delays
and $x_N=x+(11/(3\pi^2))\log M_{0,N}$.
This gives (3) on each vector. By
Coefficients (2) the denominator in
each elimination is bounded below by
$1/2$ in modulus eventually, for both
computations. The division, subtraction
and finite sum have bounded derivatives
there on the bounded inputs. This
proves (3). The same estimate applies
to $k_1=(1+|q_N|^2)^{-1/2}$ and $\hat u$
recovered from these quantities.

## 2. Physical error on all polynomial products

At fixed observing level $s$ and period $d$
use the whole output and incident list $I$
of Rough §1. This includes the stabilized
graph and all centered exterior coordinates,
arbitrary fixed physical polynomial weights
and all joint coincidences. Use the same
list of local subtractions $\mathcal B_N$
as there, with the corrected numerical parts.
Let $Z_N=k_1/(a_N\Lambda_N)$ be the full
normalization of the current. Let
$\operatorname{div}_N$ be Parts (1), with
the negative sign on the central profile
derivative, and $J_N^\sharp,J_N^\flat$
the two spin projections of Matrix (1).
At bounded joint test norms,
$$
 \begin{aligned}
 \|\mathcal B_N(Z_N\mathcal E_2)\|_{\rm TV}
       &\le C_{s,d,I}\exp(C S_N^{1/2}),\\
 \|\mathcal B_N(Z_N\operatorname{div}_N(v))\|_{\rm TV}
       &\le C_{s,d,I}(1+\beta_N)|v|,
                     \qquad v\in\mathbb C^2.                       \tag{4}
 \end{aligned}
$$
The first line is Rough (1) and Support
(4) for the charge-plus part. In the
second line the two multipliers of the
positive derivatives of $J_N^\sharp$
and $J_N^\flat$ are
$$
    -\frac{k_1(v_1-v_2/2)}{\hat u_1-\hat u_2/2},
                    \qquad -\frac{k_1 v_2}{\hat u_2}.
$$
Use Matrix (1) on the entire products,
Trace (2) and the uniform bounds of
Support (2) and Limits (1). In particular
the trace inverse can cost a factor
$\beta_N$. Here $S_N=\exp((\log\log x_N)^2)$.

The total error in replacing the two
counterterm coefficients by (2) in
each physical row is therefore at most
$$
 C_{s,d,I} M_{0,N}^{-1/4}
        \big(1+\beta_N+e^{C S_N^{1/2}}\big)
            \le C'_{s,d,I} M_{0,N}^{-1/5}.                        \tag{5}
$$
Indeed $S_N^{1/2}/\log M_{0,N}\to0$.
The bound applies if the charge-minus
gauge equation alone is used as well.
There is no multiplication of an error
in a continuum limit by a growing
coefficient. The comparisons in (4)
are at the same cutoff.

## 3. The signed remainder

Combine Parts (2), Support (2), (4)
and (5) above. For each $i$,
$$
 \boxed{\displaystyle
 \left\|
 \mathcal B_N(Z_N b_i)
 -(e_N^i)^{[r]}\mathcal B_N(Z_N\mathcal E_2)
 -\mathcal B_N\big(Z_N\operatorname{div}_N(
                               (\kappa_N^i)^{[r]})\big)
 \right\|_{\rm TV}
       \le C_{s,d,I} M_{0,N}^{-1/20}.}                             \tag{6}
$$
In fact the two charge-plus terms before
replacement cost at most
$C_{s,d,I}(1+|e_N^i|)a_N^{1/20}$.
For the sum replace the two coefficients
in (6) by $q_N^{[r]}-1$ and
$(\hat u/k_1)^{[r]}-(1,0)$. These are
the same finite linear combinations in
the contact terms. The term at charge
minus left after subtraction in (6)
before the replacement is the completion
of the actual $\Delta_N^i$ in Parts.

One may drop the failed region in the
first two terms of (6) for the common
root mask of Rough §2 at additional
cost $C_{s,d,I,\epsilon}
\exp(-S_N^{2-\epsilon})$ for each fixed
$0<\epsilon<1$. No spacing power is
asserted on this extra cost. Equivalently
one may restrict just the coefficient
calculation (2) for each $b_i$ to the
successful part. For a failed term (2)
is first read at $N-1$. Its size from
the first step, with the column subtraction,
is at most $C'_j e^{-4S_N^{2-\epsilon}}$
in the proof of Rough (3). Lift the first
reading and the finite regenerated series
through $r$ as in that proof. This gives
at most $e^{-2 S_N^{2-\epsilon}}$ on
each vector change. The denominator,
(4) and (5) give the same additional
physical error as for dropping the
failed part of the insertion. In doing
this keep the constant third field vector
in the calculation of the denominator,
changing only its three subtracted rows.
It need not be the exact reading of a
masked third column.

Finally, with $(\ell_N^i)^{[r]}$ computed
as the quotient of the second current
coefficient by the second entry of
$(\hat u/k_1)^{[r]}$, the difference
from $\ell_N^i$ costs at most
$C_d\beta_N M_{0,N}^{-1/4}$ by (3),
Weights (2) and the nonzero trace limit.
This gives precisely the same six limiting
weights. In particular the coefficient
choice in (6) does not change the physical
current normalization. Equations (5)–(6)
control the signed combination. They do
not bound the gauge summand by itself
by a quantity tending to zero.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
