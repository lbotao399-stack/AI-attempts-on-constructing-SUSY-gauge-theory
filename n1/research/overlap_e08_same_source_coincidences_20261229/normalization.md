# The defect at the original velocity and at the calibrated velocity

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E08.2 and E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## 1. Coefficients before the estimates

Work under [Test](test.md). Use
[Coefficients (1)–(7)](../overlap_adjoint_20261205/overlap_local_ward_coefficients_dec28.md)
for the original operator in both
charges and [Physical line (5)](../overlap_adjoint_20261205/overlap_physical_current_line_dec26.md)
with its reflected phase for the
physical pair. Thus $Z_N=k_1/(a_N\Lambda_N)$
is the multiplier of the converted
equations. The original insertion is
$Z_N/(h_N t_N)$ times the sum of
the original $B(o)$ on the profile,
where $h_N,t_N$ are the slot and
connection weights. The accompanying
odd variation is $Z_N g_0/(h_N t_N)$
times the original $Q_\xi$. The two
bare velocities give respectively
$2Z_N/(h_N t_N)$ on the clover
spinor shift and $Z_N g_0^2/(2h_N t_N)$
on the sum of the two endpoint link
terms. Use the common choice of phase
and of the energy and selected inverse
couplings. [Modulus (1)–(2)](../overlap_adjoint_20261205/overlap_absolute_modulus_dec27.md)
gives the conversion in Coefficients
§5, with limit $1/4$ for that ratio.
It applies to the current and variation
together.

Write $B=Z_N b$ for the **converted**
insertion, $F=Z_N\mathcal E_1$,
$A_2=Z_N\mathcal E_2$. Its six parts
are those of [Rows §1](../overlap_adjoint_20261205/overlap_complete_breaking_dec26.md).
The kinetic row retains $2D-K$,
and the gauge response the two
endpoints of the differentiated
overlap cubic and **both** one-slot
corrections in
[Super (9a)](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md).
For example, differentiation of an
undivided minor of $CD$ has the
row derivatives in their original
places and the additional term
$$
   \tfrac12(C\mathcal X D)_{ij}
       M_{r+2}(CD;e^i,e^j,f_1,\ldots,f_r).
$$
This follows by differentiating the
positive Grassmann exponential and
placing its two evaluations first.
It includes rank changes. Paired
with the original odd link velocity
and the field-order sign it gives
the cubic coefficient
$-Z_N g_0^2/(4h_N t_N)$ at the
stated placements. There is no
derivative of a logarithm of a
vanishing Pfaffian. Keep the original
transpose on all other terms, including
the equation subtraction, conditional
law and transports, when using the
Ward interpretation. Here another
breaking in a product is a spectator
in the sense of Startup. The statement
is about the product of the insertions,
not a new rule for differentiating
one breaking by another.

## 2. The two remainder estimates

Let $\mathsf S$ be the sum of the six
brackets in [Agreement (3)](agreement.md)
and take the actual current change
$(1-r_N)J_N^\sharp+J_N^\flat$
on the positive central profile
difference. In the normalization of
Coefficients (13), the two corrected
defects satisfy at finite cutoff
$$
 \begin{aligned}
    \mathcal R_1
       &=B+(1-r_N)J_N^\sharp+J_N^\flat
         =\mathsf S+(q_N-1)A_2,\\
    \mathcal R_{q_N}
       &=\mathcal R_1+(1-q_N)A_2=\mathsf S .                        \tag{1}
 \end{aligned}
$$
The second line changes the relative
link velocity together with its
variation. The first line keeps the
original velocity one. The equality
uses the first two lines of Agreement
(3). It is exact on each **same**
reading of every sublist, with
the incidence convention of Test.
This conclusion does not arise from
a bound on the action coefficients
separately.

Define $\|U(R)\|_{\Sigma,*}$ as the
sum over the assignments of the
variations on the stated graph and the
entire retained history with the slot
$R$ and a fixed complementary word.
Then on the fixed physical graph
$W_0$, at fixed $q,t,d$, one has
$$
 \begin{aligned}
      \|U(\mathcal R_1)\|_{\Sigma,0}
          &\le C\big(e^{-c y^{1/40}}+|q_N-1|\big),\\
      \|U(\mathcal R_{q_N})\|_{\Sigma,W}
          &\le C e^{-c y^{1/40}} .                                \tag{2}
 \end{aligned}
$$
The second norm keeps even the larger
graph of Measurements. These conclusions
allow arbitrary coincident positions
and further original rows, including
further complete breakings, in the
normalized complementary word.
For a growing graph in the first
line one can use the factor $R^{m/2}$
of Vertices on $|q_N-1|$. For a
deterministic reweighting followed by
the norm of the sum use the first
bound without this factor on all of
$W$.

Indeed for each bracket the pure
unmeasured bound is $C H_t^{-1/20}$
by Several (6) in Agreement. Even
the polynomial absolute envelope of
the full-graph comparison absorbs
that power with error bounded by the
second line of (2). Apply
[Measurements (2)](measurements.md)
before summing the assignments. The
remaining $A_2$ has bounded unmeasured
norm by Rows (3) and Several (1),(6).
Hence [Vertices (1)–(2)](vertices.md)
give the first line and both variants.
The same estimates apply to a failed
label with the separate conclusion of
[Rough (5)](rough.md) in the original
physical prescription. See [Force (3)](force.md)
for the difference between any of the
specified force representatives.

Under [Transport (4)](transport.md)
the particular direction
$J_N-q_N A_2+F$ has zero profile
transfer and zero comparison in
Transport (1). It therefore does
not occur in the equations for
$z_s,r_s$ there. Its actual insertion
as $\mathsf S$ remains, with all
its original incidents. The same
argument proves (2) in that second
prescription, since the transformed
$A_2$ is bounded by the finite
substitution estimates of Transport.
One does not need the physical Ward
identity on the full retained history
for this bound. The sign and phase
conversion of §1 preserves vanishing.
For the limiting **unadjusted**
breaking and variation use
$-J^\flat$ and $-J$ respectively
in their completed physical slots,
as in Coefficients (14).

## 3. Precise scope of the comparison

The [archived review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1113#issuecomment-8140527944)
and the later
[scope response](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1569#issuecomment-8182910305)
distinguish the domain questions.
Here is what the estimates do on
the adjoint original-links route.

* The measured fermion assignments
  in Measurements are resolved before
  the absolute sum. They include
  every actual site in the tree factors
  of [Averages §4](../overlap_adjoint_20261205/overlap_reconstruction_averages_dec27.md),
  the unpaired letters, mixed sites,
  ordinary fine contacts and shared
  births. A width sum in a mixed
  coefficient is not kept under the
  norm. The physical product, including
  its use of (3) in Agreement and its
  local numbers, is kept together.
  The estimates do not resolve a
  logarithmic derivative of a zero
  minor or a color summand cut inside
  a transport. The small **gauge**
  averages can require summation.
* Arbitrarily many **fixed**
  microscopic breaking insertions
  are allowed as products with the
  local coefficient system of Test.
  Off the physical coincidences the
  corresponding incident terms vanish
  for separated supports at sufficiently
  large cutoff, up to the stipulated
  displacements. There is no estimate
  claiming that every individual
  unsubtracted coincident distribution
  has a limit. The finite inverse in
  Test makes its removed terms explicit.
* The sole scalar ratio in the
  comparison of the two equations is
  covered by [Deletion (1)](../overlap_adjoint_20261205/overlap_deletion_scalar_dec28.md).
  All coefficients of the output
  and of the draws from any fixed
  sufficiently late level through zero
  are allowed. There is no claim of
  a small conditional density on the
  whole sequence of **eliminated**
  fields up to $N$. In particular
  the signed estimate at a site in
  Sites §2 could not be used after
  an arbitrary such test.
* The link sign derivative uses its
  original Wilson-kernel control. The
  full massless fermion response
  includes all ranks by §1. The
  failed-source estimate uses the
  whole row including its overlap
  terms. No cutoff on the kinetic
  spectrum was made. This is not
  an estimate of the different
  low-window comparison in D01.2.

The question whether the last two
stronger raw observables are required
by the physical gate needs the
independent scope decision. Nothing
in this note changes that gate or
any assessed grade.
