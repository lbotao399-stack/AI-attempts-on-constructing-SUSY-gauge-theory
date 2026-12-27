# The full failed region in current units on coincident products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **8650434429aefe368c251089f4e588d76568c45c**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Transport (1)–(2)](overlap_channel_transport_dec27.md)
  **02fd3ce9e20f27a6548e8d090100dced22ef2bc2**.
* [Support (1)–(7)](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.
* [Breaking (2)–(17)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Parts (1)–(8)](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Matrix §§1–3](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Trace (1)–(2)](overlap_regulator_trace_dec27.md)
  **ddbd7eeca8e73e6c5bfd441a3d6dbb4200ff4f2b**.
* [Step §§1–2](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Products (1)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Output (1)–(5)](overlap_variation_output_dec27.md)
  **797288575d8246151fb0da4e30a300594f51e840**.
* [Graph §§1–3](overlap_variation_graph_dec27.md)
  **ae47b6bfaefde288240025c3576c762f8f9ab318**.
* [Joint §§1–2](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Limits (1), (8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Equations §2](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Weights (6)–(9)](overlap_regulator_weights_dec27.md)
  **56cc8e48f68d61a2cff39613d2a56eb4ef582ecc**.


## 1. A fixed completion of the gauge equation

Take the schedule of Transport, with all its
physical selections. Use the plus output and
the two charge parts $b_i^{(-)},b_i^{(+)}$
of each of the six breaking terms of Parts.
Write $\mathcal E_2$ for the gauge equation,
$Z_N=k_1/(a_N\Lambda_N)$ for the current
normalization and $\rho_N$ for the **channel
norm** of Transport. The insertion spacing
is $a_N$ and $0<k_1\le1$. At fixed period $d$
and observation level $s$ let $\mathcal B_N$
be the completed insertion of Support §1
with the full list $I$ of physical polynomial
fields. Its norm $\|\cdot\|_{\rm TV}$ is
total variation on the history to zero
with every centered output coefficient kept.
We also allow the measured graph of Output
§3. The list may be empty, dimensions are
arbitrary fixed ones and positions may all
coincide. Use bounded sets of smooth joint
profiles in the required finite norms.

Use the freedom in Matrix (4) once. On
$\rho_N^{-1}\mathcal E_2^{(-)}$ use a
distinguished label of weight $9/2$ and
construct its contacts by Products (4)–(5),
(8) as in Breaking (17), with this given
singleton. Multiply back by $\rho_N$.
This rule is linear, uses the same physical
$T_N$ on each remaining sublist, and is
independent of any spectator and of the
measured test. For all other rows use
Support (1), i.e. this very completion on
the equation, the actual current completions
on the central derivatives, and Breaking
(14) on the small remainder. Keep the
corrected numerical terms throughout.
Charge plus has the prescription of
Breaking (16a) and Support §3.

For this choice,
$$
 \begin{aligned}
 \|\mathcal B_N(\rho_N^{-1}\mathcal E_2^{(-)})\|_{\rm TV}
      &\le C_{s,d,I},\\
 \|\mathcal B_N(Z_N\mathcal E_2^{(-)})\|_{\rm TV}
      &\le C_{s,d,I}\exp(C S_N^{1/2}) ,
 \end{aligned}                                                     \tag{1}
$$
where $S_N=\exp((\log\log x_N)^2)$ for
the reference inverse coupling $x_N$.
All estimates are beyond the successive
thresholds of the cited proofs. They hold
also in the reflected channel.

**Proof.** Let $M_{l,N}=a_l/a_N$. First
control the singleton at level $l$. In
Breaking (7) the effective vector of
$\mathcal E_2^{(-)}$ is bounded and its
third field coordinate tends to one.
For any small $\epsilon>0$ the corresponding
column uses
$$
 \rho_N^{-1}\|\mathcal M_l\cdots\mathcal M_{N-1}\|
 \le \|(\mathcal M_0\cdots\mathcal M_{l-1})^{-1}\|
 \le C_\epsilon M_{0,l}^{1/2+\epsilon}
$$
by Breaking (1), (4), (6) and Parts §2.
For the unread part and the subtracted
lower readings use Breaking (10), (16)
with $\rho_N^{-1}\le C/(a_N\Lambda_N)$.
The raw step is included by Breaking,
Lemma 1, with the differentiated weight
as in Equations. Absorb the level-dependent
stencil bounds by first using a smaller
$\epsilon$ in these estimates. This gives
the first line of Products (6) at weight
$9/2$, also in the larger profile norms
used for several positions.

For a block containing this label and
$J\subseteq I$ let
$$
        w_J=\tfrac92+
             \sum_{\substack{i\in J\\\mathrm{fields}}}
                           (\Delta_i-4)
$$
with $\Delta_i$ the individual dimensions.
For nonempty $J$ take initial unread array
zero and set the lower reference readings
to zero precisely as in Products (4). Each
forcing partition contains one block with
the distinguished label. Applying Products
§3 inductively with the singleton bound
above gives
$$
 C_{\epsilon,I} M_{0,l}^{w_J-4+\epsilon}                            \tag{2}
$$
per root on the array, readings, contact
coordinates and scalar. Explicitly one
chooses the smaller exponent on each proper
block to leave the reserve of Products (7).
The zero-reading multiplier in these units
is $C_jL^{-1}$ before the reserve, with
$j=J_{l+1}$ and $L=L_{l+1}$. No extra
$L^{1/20}$ is needed. The upward sum uses
the first line of Products (6) in the same
way, with no decaying factor on this label.
Below the reference level the number of
steps is fixed. The local field terms and
numbers have the weights and powers of
Breaking (15). In particular an odd
singleton has no extracted number. For
the multi-label scalar use the local part
of Products (8). The sum of the remaining
bounds is at most
$$
  C_I\sum_{\substack{0\le l\le N\\\mathrm{levels}}}
                   M_{0,l}^{-9/10}
            \le C_I/(1-3^{-9/10}).
$$

At the observing level retain the density
as in Output §2. Every coefficient has
one distinguished block with (2) or its
scalar remainder, the other blocks having
Products (6). The finite site counts,
the unmarked exponential, the whole exterior
norm and the vacuum lower bound give
$C_{s,d,I}$ by Limits (1). The finitely
many local subtractions below this level
satisfy the same bound. The additional
draws are probability kernels with bounded
fixed-level exterior maps. Joint profiles
follow by the Fourier expansion of Limits
§4. Thus the estimate holds before pairing
with any particular bra. For the graph
use Output §3 and Graph (2). On the
physical terms all coefficients have
at most fixed inverse-spacing powers by
(2) at $l=N$, the scalar sums and the
stencil estimates. On the equation itself
Graph applies with the differentiated face
and both orders in the deletion rule.
Tensoring with the common probability
law preserves variation. This proves the
first line of (1). Multiply by
$k_1\rho_N/(a_N\Lambda_N)$ and use Transport
(2) to get the second.

## 2. Failed plaquettes before any gauge subtraction

Let $\chi_N(o)$ be the indicator of a
failed plaquette in the prescribed
signed-permutation invariant inspection
region at the original root $o$ of radius
at most $b_N=\lceil(\log x_N)^2\rceil$
in lattice units. Failure means chord
greater than $S_N/\sqrt{x_N}$. Use this
**same root mask** on the entire row in
each charge, including both one-slot
contributions to the overlap variation.
For charge minus alone also allow the
failed-stencil split of Support §2 on
the individual block chains. Denote the
resulting failed piece by $G$. For the
whole root split one may take any one
of the six $G=\chi_N b_i$, including
both charges.

**Theorem.** For every fixed $0<\epsilon<1$,
$$
 \boxed{\qquad
         \|\mathcal B_N(Z_N G)\|_{\rm TV}
            \le C_{s,d,I,\epsilon}
                    \exp\{-S_N^{\,2-\epsilon}\}.
          \qquad}                                                  \tag{3}
$$
This is the insertion **with** its gauge
part. In particular no residual multiple
of the gauge equation needs to be carried
from the failed region. The assertion is
for the completed products of §1. With
$I$ empty it applies directly to the raw
row against all the indicated output tests.

**Proof.** Recall the linear decomposition
in Support (1) of a charge-minus piece,
$$
 G=e_N(G)\mathcal E_2^{(-)}
         +\operatorname{div}_N(\kappa_N(G))+\Delta_N(G).
$$
Here $e_N(G)$ is the third field coordinate
of its effective vector divided by that of
$\mathcal E_2^{(-)}$, and $\kappa_N(G)$
is the two-current coefficient after this
elimination and summation by parts. In
Support §2 replace the target first-step
gain $e^{-4S_N}$ by
$e^{-4S_N^{\,2-\epsilon}}$. Indeed, for
$j=J_N$ the actual price is
$C'_j e^{-c'_j S_N^2}$ before the finite
losses. Step (3) implies
$$
      c'_j S_N^\epsilon
         \ge
  \frac{\exp(\epsilon(\log\log x_N)^2)}
                   {(1+\log\log x_N)^{1/10}}
                   \longrightarrow\infty .
$$
The logarithms of the finite powers of
weak units and windows in Support §2 are
bounded by a fixed polynomial in
$1+\log\log x_N$ times $1+\log x_N$.
That is smaller than $S_N^{2-\epsilon}$
eventually. The shared failed decision
remains present even when the incident
lists supply a scalar or contact in the
first integration. This uses one gain per
actual failed site, with all earlier
negative decisions retained, and the
block-chain estimate before absolute
summation of paths.

Exactly as in Support §2 start the reading
recursion at $N-1$, using the **actual**
columns transported from $N$. The inverse
of the last matrix costs at most $4L_N^{1/2}$.
Each earlier step of the lifted unread
sum has gain $4C_j/L_{l+1}$ at $j=J_{l+1}$.
The remaining stencil factors and the
bounded denominator leave
$$
           |e_N(G)|+|\kappa_N(G)|
                  \le e^{-2 S_N^{2-\epsilon}} .
$$
Support (2) controls the completed remainder
and the two completed divergences with the
same contacts as §1. Using (1) for the
previously undetermined term gives
$$
 \|\mathcal B_N(Z_N G)\|_{\rm TV}
 \le C_{s,d,I}\left[
  \big(e^{C S_N^{1/2}}+1+\beta_N\big)e^{-2S_N^{2-\epsilon}}
                      + a_N^{1/20}\right] .                        \tag{4}
$$
For the root split in charge plus use
Support (4) on the whole kinetic row and
the whole overlap variation separately.
This adds at most $C_{s,d,I}a_N^{1/20}$.
Here the relevant weight $7/2$ is excluded
by the separated reflected test and charge
selection of Support (5). A price
$e^{-c'_j S_N^2}$ alone could not exclude
an inverse-spacing power. In particular
we do not split individual hops of those
two charge-plus equations by different
masks.

Since $x_N=x+(11/(3\pi^2))\log(a_0/a_N)$,
$$
     a_N^{1/20}
       =a_0^{1/20}\exp\{-3\pi^2(x_N-x)/220\},
       \qquad
     \frac{S_N^{2-\epsilon}}{x_N}
       =\exp\big((2-\epsilon)(\log\log x_N)^2-\log x_N\big)
                      \longrightarrow0 .
$$
Also $\beta_N\le2x_N$ and $\log x_N/S_N\to0$.
These inequalities give (3). The measured
graph replacement of Support §3 costs an
arbitrary positive power of $a_N$, which
obeys the same comparison. All these bounds
are taken first at fixed $s,d$. The failed
term is zero in the ensuing selected period
limit.

## 3. Restriction to the successful region

For the root test the same (3) holds with
$G=\chi_N\mathcal E_2$. In charge minus
the gauge row is admissible by Breaking,
Lemma 1, with the very same chain costs
and failed face estimate. Apply the
argument of §2 to this insertion, completing
its failed part by the decomposition there.
In charge plus it is the negative of the
overlap part already treated. Define the
successful part of the gauge equation by
subtracting this completed failed part
from the fixed completion in §1. This
preserves the sum exactly, also for
numbers. On charge minus it agrees with
the linear decomposition since the
ungated equation has $e_N=1$, zero
current coefficient and zero remainder.

In Weights (9) let $e_N^i$ be the gauge
coefficient of the **full** $b_i^{(-)}$,
$\ell^i$ its limiting trace weight and
$J_N^\flat$ the trace projection of the
conserved combination. Write the Euclidean
derivative contraction as in that equation.
With the same completions,
$$
 \lim_N\left\|
  \mathcal B_N\big(Z_N(1-\chi_N)b_i\big)
   -e_N^i\mathcal B_N\big(Z_N(1-\chi_N)\mathcal E_2\big)
   +\ell^i\mathcal B_N\big(J_N^\flat(\partial f)\big)
          \right\|_{\rm TV}=0 .                                    \tag{5}
$$
Indeed the change in the norm from Weights
(9) is at most $C_{s,d,I,\epsilon}
(1+|e_N^i|)e^{-S_N^{2-\epsilon}}$ by (3).
The coefficient is bounded by Parts (2).
The growing sums of original roots and
all their incident sublists were included
before this comparison. The charge-plus
completions for a complement are always
taken by the same subtraction.

Equation (5) localizes the remaining gauge
comparison. The bound (1) does not show
that multiplying the successful term by
$e_N^i$ or $q_N-1$ makes it vanish. No
estimate of a raw product with its local
subtractions deleted at coincidences
is implicit in (3). The force comparison
with continuum curvature is separate.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
