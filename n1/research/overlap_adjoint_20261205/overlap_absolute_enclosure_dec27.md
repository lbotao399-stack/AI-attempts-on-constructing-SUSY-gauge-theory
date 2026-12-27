# The opposite flux on the original clover times a gluino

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

* [Affine (1)–(9)](overlap_absolute_affine_dec27.md)
  **19657718ceda0f542cd72a61de23152f1ac0c417**.
* [Vectors (1)–(7)](overlap_absolute_vectors_dec27.md)
  **b96aca39e44a0c2464a182a26b1a718ab8ea6b2c**.
* [Contact (1)–(3), §4](overlap_regulator_contact_dec27.md)
  **0ffe727ea77ee197c1e3dd19444332640ebde5b7**.
* [Trace (2)–(5)](overlap_regulator_trace_dec27.md)
  **ddbd7eeca8e73e6c5bfd441a3d6dbb4200ff4f2b**.
* [Matrix (1)–(2)](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Parts (1)–(5)](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Breaking (1), Lemma 1, (12)–(17)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Supercurrent (9), (9a)](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Ward (1)–(4)](ward20_current_and_defect.md)
  **b329e53892664337843c780a5750c964309e57af**.
* [Deletions (1)–(4)](overlap_composite_contacts_dec25.md)
  **02e29204efe6f5ff3735143eb36d3046fb870056**.
* [Distant §§2–4](overlap_physical_current_deletions_dec26.md)
  **edab90a8a9682744de1942fb76ac6a3278f9a0cc**.
* [Charges Lemma 1](overlap_physical_charges_dec25.md)
  **3748d6370edb846beba2f360eb611057151418b2**.
* [Words (1)–(5)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Support §§2–4](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.
* [Products (3)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Reflection (13)](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Charge §§1–4](overlap_schedule_charge_equivariance_dec27.md)
  **774f7d196de902755b396a1c8f978bb5ead849b0**.
* [Coefficients (1)–(2)](overlap_equation_coefficients_dec27.md)
  **0a46259bb8712ea3a6703948eb1bdb45b4abc0fb**.


## 1. The second incidence

Use the schedule of Coefficients (1)
with the coupling and energy selections
there. The limit in this note is at
fixed sufficiently large selected period
$d$, with the original normalized
functional $\omega_{d,N}$ at depth $N$.
Take the plus label of Affine (1). In
the field order of Contact (2), write
$$
       Y_\alpha(o)=(\gamma(F(o))\cdot X_+(o))_\alpha,\qquad
       [Y_\alpha](g)=\frac{a_N}{h_Nt_N}
       \sum_{\substack{o\\\mathrm{fine\ sites}}}
                          g(a_No)Y_\alpha(o).
$$
Here $a_N,h_N,t_N$ are the spacing, slot
and connection units, $F$ the original
clover and $X_+=P_+X$ the positive
component of the centered gluino.
The dot pairs adjoint colors.
In the Euclidean metric
$\gamma(F)=\gamma^{\mu\nu}F_{\mu\nu}/2$,
$\gamma^{\mu\nu}=[\gamma^\mu,\gamma^\nu]/2$.
Choose the plus component $\alpha$
and a negative output $\dot\alpha$
in the reflected frame of Trace §2.
Let $f$ be one near the support of
the smooth test $g$ in a spin chart.
Use a fixed separated charge-two
bilinear $W$ as in Vectors, outside the
support of $f$, with positive margins.

Write $\bar J_N(\partial^c f)$ for the
reflected component of the current of
Matrix (1) on the physical central
derivative of $f$, contracted with the
Euclidean metric. Use $Z_N=k_1/(a_N\Lambda_N)$,
where $k_1$ is the positive first
equation coefficient and $a_N\Lambda_N$
the current scale in Breaking. Use
$\beta_N$ before the collar shift,
$g_0^2=4/(\beta_N-2\kappa)$ with collar
slope $\kappa$, and the reflected
relative link coefficient $\bar q_N$
of Parts. With $C$ the charge matrix,
$t^\rho_{\alpha\dot\alpha}
=(\gamma^\rho C^{-1})_{\alpha\dot\alpha}$
of Charges, and $\mathsf M_+=X^T C P_+ X/2$
as in Vectors (1), put
$$
 D_{d,N}=-t^\rho_{\alpha\dot\alpha}
       \omega_{d,N}\left(
          \frac{a_N}{\beta_N}\mathsf M_+[\partial_\rho g]\,W
                    \right).
$$
The minus sign differentiates the field.

**Proposition.** With these components,
$$
 \boxed{\displaystyle
 \frac{Z_N}{\beta_N}\,
     \omega_{d,N}\big(\bar J_N(\partial^c f)[Y_\alpha](g)W\big)
   =\frac{a_N g_0^2 Z_N^2}{h_N^2 t_N^2}
                          \big(2\bar q_N D_{d,N}+o(1)\big)
       +o(1).}                                                     \tag{1}
$$
Both errors tend to zero for each
fixed test. They are kept separate
since the prefactor on the right has
not yet been estimated. The proof also
holds with the two chiralities exchanged.

## 2. The equations at a single incident slot

By the reflected version of Contact
(1), inside this product,
$$
 \bar J_N(\partial^c f)=
    -Z_N\overline{\mathcal E}_1(f)
    +Z_N\bar q_N\overline{\mathcal E}_2(f)
    +Z_N\sum_{\substack{i=1,\ldots,6\\\mathrm{breaking\ parts}}}
                       \bar\Delta_N^i(f).                          \tag{2}
$$
The two equations are the gluino and
link rows of Supercurrent (9), (9a).
The remainders are those of Affine (1).
The charge of $Y_\alpha W$ is $1+2=-1$
modulo four, so the full equations can
be used on this ordered product before
projecting the output of the deletion.
This step retains all saturated sectors
by Words (5).

For $\overline{\mathcal E}_1$ the
internal deletion in Deletions (1)
removes the one letter of $Y_\alpha$.
At every fixed link configuration its
remaining coefficient multiplies the
matrix element of $W$ alone, which is
zero by charge. Every deletion of a
letter in $W$ has the bound of Distant,
$$
            C_{d,f,g,W}a_N^{-C'}e^{-c\delta_0/a_N},                \tag{3}
$$
where $\delta_0>0$ can be taken smaller
than the support margins. This includes
the finite sums and all external factors
by Breaking (12).

For $\overline{\mathcal E}_2$ use both
link placements of Ward (2), at each
root with its indicated color and
direction $\nu$. Use a dot for this
derivative, $i$ for the coordinate of
the multiplying letter at that root
and $B=\dot D C^{-1}$ for the skew
matrix of Deletions, where $D$ is
the original half-overlap. With the
Clifford multiplier on $i$ understood,
the four terms inside the right side
of Deletions (4) in operator order
for the word $Y_\alpha W$ are
$$
 \begin{split}
      &X_i\,\dot{(Y_\alpha W)}
       -X_i(\dot D X)_l\,\partial_l(Y_\alpha W)
       -B_{il}\partial_l(Y_\alpha W)\\
      &\hspace{36mm}
         +\tfrac12 X_i B_{lm}\partial_l\partial_m(Y_\alpha W).
 \end{split}                                                       \tag{4}
$$
Here $\partial_l$ deletes the letter
in coordinate $l$ from the left. The
repeated $l,m$ use the complete
fermion coordinates with their dual
deletions in the order of Deletions.
The factor outside is $-g_0^2/2$.
Terms with two fewer letters acquire
the additional sign $\mathrm i^2=-1$
in field order by Reflection (13).
The first two terms in (4)
keep their relative signs and their
sign relative to the force.

Ordinary differentiation cannot hit
$W$ by separation. A deletion on $W$
has (3) since the chain for $\dot D$
passes through one of the varied links.
The double deletion needs at least one
such hit. With $Y_\alpha$ deleted in
the $B_{il}$ term the remaining
matrix element again vanishes by
the charge of $W$. Thus it suffices
to evaluate
$$
     -\tfrac12 X_i\dot Y_\alpha
        +\tfrac12 X_i(\dot D X)_l\,\partial_l Y_\alpha             \tag{5}
$$
with the Clifford factor, after removing
$g_0^2$ and both slot and connection
divisors. In the expression with $[Y]$
there is also the explicit $a_N$.

Root both terms at the site $z$ of
$Y_\alpha$. In the first the varied
link belongs to one of its clover
loops, so $f=1$ on its two placements
for large $N$. In the second $l$ is
at $z$. Any change from replacing
$f$ by one requires a chain reaching
a distance at least $\delta_0/a_N$
after decreasing the margin. This
includes the seam of a lift of the
chart. The resulting error has (3).
Keep the chain with the original spin
signs on shorter displacements, using
the frame from $z$.

In more detail the blocks of Breaking,
Lemma 1, and Support give at identity
a bound $C(1+n)^{C'}e^{-cn}$ on the
sum at chain length $n$, including the derivative
placement, the other end and the root
of the varied link, with one end at
$z$. Indeed the derivative is on
one factor, its two subchains have
summable rows and columns, and the
root has two placements. Equivalently
sum over shells in the length on the
two sides of the derivative using
the block bound and pay the number
of sites in each shell by a polynomial
in $n$. For real admissible links the
uniform long-chain bound yields (3)
using the microscopic word estimate of
Distant. In the regular tests with
derivatives to the scheduled order
the same block expansion costs $C_{J_N}$
in the one-label norm, where $J_N$
here denotes the index of Step in
Coefficients. The additional clover
is undivided. There are exactly two
open slots in each term of (5) and
their common divisor $h_N^2$ in
Vectors pays their weights. This
is the derivative block estimate in
Contact §4 with one end fixed and the
links and letters kept on their full
support. Use the original flag rule
on failed tests. Thus the sum in (5)
has the second admissible form of
Vectors §1. Retain its charge-two
component beside $W$.


## 3. The affine slot on the clover variation

In the second term of (5),
$\partial_l Y_\alpha$ contains an
undifferentiated clover. It vanishes
at identity on both the constant
and affine two-slot tests. Its
contribution after site summation
and division by $\beta_N$ tends to
zero by Vectors (2).

At identity sum the first term of
(5) over all roots of the derivative
using $f=1$. By Ward (2) the coefficient
on a positive link $(x,\nu)$ with
the adjoint component left open is
$$
      (\gamma_\nu X_+(x))_{\dot\alpha}
       +(\gamma_\nu X_+(x+\nu))_{\dot\alpha}.
$$
For an affine spin test in microscopic
units its forward difference in
direction $\mu$ is exactly
$2(\gamma_\nu\partial_\mu X_+)_{\dot\alpha}$.
Each of the four positively oriented
loops in Ward (1) has circulation
$$
   2\big(\gamma_\nu\partial_\mu X_+
          -\gamma_\mu\partial_\nu X_+\big)_{\dot\alpha} .
$$
The opposite traversal uses the
negative coefficient, and the
derivative of $U_p-U_p^{-1}$ is
twice that of $U_p$ at the identity.
Thus the clover average has the
factor $4\cdot2/8=1$. A constant
link velocity has zero circulation.
This also kills the test with a
constant first slot and an affine
second slot before antisymmetrization.

Contract the result with
$\gamma^{\mu\nu}/2$ and the coefficient
$-1/2$ of (5). In the order of the
two odd letters the reading is
$$
  -\sum_{\substack{\beta=1,2\\\mathrm{positive\ spin}}}
        (\gamma^{\mu\nu})_{\alpha\beta}
        (\gamma_\nu\partial_\mu X_+)_{\dot\alpha}
                         \cdot X_{+\beta}.                        \tag{6}
$$
Here the matrix entries are those
of the Weyl blocks in Charges. For
the reduction one can use the free
odd derivations $\mathsf Q^0_\alpha$,
$\overline{\mathsf Q}{}^0_{\dot\alpha}$
of Charges (3)–(4), just as identities
of polynomials on the free jets.
Indeed with their nonzero constants
$c_1,c_2$,
$$
 \begin{aligned}
  \mathsf Q^0_\alpha\mathsf M_+
       &=c_1(\gamma(F)C^{-1}C P_+X)_\alpha
          =c_1Y_\alpha,\\
  \overline{\mathsf Q}{}^0_{\dot\alpha}\mathsf M_+&=0,\\
  \overline{\mathsf Q}{}^0_{\dot\alpha}Y_\alpha
      &=c_2\sum_{\substack{\beta=1,2\\\mathrm{positive\ spin}}}
          (\gamma^{\mu\nu})_{\alpha\beta}
          (\gamma_\nu\partial_\mu X_+)_{\dot\alpha}
                        \cdot X_{+\beta}.
 \end{aligned}
$$
The two terms from the odd derivative
of $\mathsf M_+$ agree by skewness of
$C P_+$. The algebra on this bilinear
is $-2c_1c_2\,t^\rho_{\alpha\dot\alpha}
\partial_\rho\mathsf M_+$. Thus (6)
reduces to $+2t^\rho_{\alpha\dot\alpha}
\partial_\rho\mathsf M_+$ modulo the
free Dirac equations.

More explicitly the Fierz identity in
the proof of Charges (4), multiplied
by $C$ on the positive spin index
and by $\gamma^\mu$ on the opposite
output, gives for positive $\beta,\sigma$
$$
 -(\gamma^{\mu\nu})_{\alpha\beta}
       (\gamma_\nu)_{\dot\alpha\sigma}
   = 2t^\mu_{\alpha\dot\alpha} C_{\sigma\beta}
       +\delta_{\alpha\beta}(\gamma^\mu)_{\dot\alpha\sigma}.
$$
Here $\delta_{\alpha\beta}$ is the
identity matrix entry. The last term
comes from the metric part of
$\gamma^\mu\gamma^\nu$.
Pair with $\partial_\mu X_{+\sigma}$
followed by $X_{+\beta}$, summing over
the two positive spin coordinates
in this frame. The exact additional
term in (6) before division is
$(\gamma^\mu\partial_\mu X_+)_{\dot\alpha}
\cdot X_{+\alpha}$, the negative of
the equation reading in Vectors §2.
This uses no assumption on the
interacting flux.

Vectors (2) gives, including the factors
removed in (5),
$$
 \frac{h_N^2t_N^2}{\beta_Ng_0^2}\,
   \omega_{d,N}\big(\overline{\mathcal E}_2(f)
                         a_N^{-1}[Y_\alpha](g) W\big)
         = 2 D_{d,N}+o(1).                                         \tag{7}
$$
The same left side with the first
equation satisfies (3). This calculation
used the derivative of the weight at
every collar zero.

## 4. From the local subtraction to the raw product

For a single $\bar\Delta_N^i$ in (2)
use the incident operation of Affine.
Its contact is $\mathcal D_N[v_N]$
in the notation there, with the two
slot divisor $h_N^2$ and with the
second input $a_N^{-1}[Y_\alpha](g)$.
All derivative terms on $f$ vanish
since $f=1$ near $g$. The remaining
terms on $fg$ and $f\partial_\rho g$
are exactly the first type in Vectors
§1. In particular $\mathcal D_N$ at
this endpoint is the bare stencil lift.
There is no number. Apply Vectors (2)
to $h_N^2(t_N^2/g_0^2)\mathcal D_N[v_N]$
using Affine (2). This gives
$$
       \frac{h_N^2t_N^2}{\beta_Ng_0^2}
             \omega_{d,N}\big(\mathcal D_N[v_N]\,W\big)
                            \longrightarrow0 .                    \tag{8}
$$
For the completed pair we need a
different estimate. By Trace (2)–(3)
one has the finite identity
$$
  \frac{Z_N}{\beta_N}[Y](g)
     = \frac{k_1}{2\beta_N\overline{\hat u_2}}\,
          \gamma^\mu\bar J_{\mu,N}(g),                             \tag{9}
$$
where $\hat u_2$ is the second bare
current coefficient of Breaking. The
ratio is bounded and the right side
has bounded reference vectors by Matrix
(1)–(2). Apply Parts (5) and Breaking
(14), (17) with these vectors and the
row $Z_N\bar\Delta_N^i$. The proof of
(17) uses just the fixed incident anchor
or its normalized average and holds for
the choice in Affine. For this ordered
pair the local term is added to the raw
product with its field-order sign in
$v_N$. Hence
$$
 \left|\frac{Z_N^2}{\beta_N}
       \omega_{d,N}\big(\bar\Delta_N^i(f)[Y_\alpha](g)W\big)
     +\frac{a_N Z_N^2}{\beta_N}
       \omega_{d,N}\big(\mathcal D_N[v_N]\,W\big)\right|
                   \le C_{d,f,g,W}a_N^{1/20}.                     \tag{10}
$$
The $a_N$ restores the second label.
In particular (8) multiplies
$a_N g_0^2 Z_N^2/(h_N^2t_N^2)$ while
the error of (10) is additive.
Combining (2), (3), (7), (8), (10)
and $\bar q_N\to1$ gives (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
