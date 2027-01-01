# One real mass polynomial bounds the whole vector of distant insertions

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. The algebra in §§1–2 holds at finite
cutoff, before gauge integration and for every allowed rank.
We use the occupation convention of
[the single Majorana law](../overlap_adjoint_20261205/chiral_occupation_source_integral.md)
and [Square (2)](../overlap_adjoint_20261205/overlap_division_square_dec24.md).
The point of taking all coordinates together is to use only
**one or two degrees** of the mass polynomial rather than the
entire convolution of labelled minors. In §3 we apply this to
the number of slots left by a remote supersymmetry contact.

## 1. The central two terms of the convolution

Use an orthonormal chiral quaternionic basis, with $p$ positive
lines. Write $W$ for an isometry onto the positive Wilson space
of quaternionic rank $m$, $\lambda_i$ for the $m$ eigenvalues
of $W^*P_+W$ counting quaternionic multiplicity. At fixed links
let $Z(t)=\sum_d z_d t^d$ be the **undivided** oriented mass
polynomial at common dimensionless bare mass $t$. Use zero for
coefficients outside the range. Write $T_{2k}$ for the vector
of undivided centered words with $2k$ different complex slots,
one entry per increasing subset. Then
\[
 \begin{split}
 Z(t)&=t^{p-m}\prod_{i=1}^m(\lambda_i+(1-\lambda_i)t^2),\\
 \|T_{2k}\|_2^2&=[t^{2k}] Z(t)^2 .                                \tag{1}
 \end{split}
\]
In particular, with $\delta=0$ if $k\equiv p-m\bmod 2$ and
$\delta=1$ otherwise,
\[
   z_{k-\delta}z_{k+\delta}\ \le\ \|T_{2k}\|_2^2
           \ \le\ (k+1)z_{k-\delta}z_{k+\delta}.                    \tag{2}
\]
For $\delta=1$ one can double the left side. This holds for the
empty word with the evident convention when its coefficient
vanishes. Zeros of the vacuum cause no exceptions.

Indeed the probability generating function of the number of
occupied positive lines is $\det_{\mathbb H}(1+(s-1)W^*P_+W)$
by the occupation law. If this number is $j$, the number of
mismatches with the positive reference is $p+m-2j$.
Substitution gives the first identity for $t>0$ and then as a
polynomial. For $m>p$ at least $m-p$ factors have $\lambda_i=0$,
canceling the apparent pole. For the second identity give every
line in Square (2) the same value $t$. A complex occupied set
contributes one factor $t$ for each **complex slot** changed
from the reference. Its determinant in absolute value is
exactly that of the word changing those slots. The creation or
annihilation order affects only the phase. Include the cases
of changing both slots or neither on a line. All other words
are zero. Thus the sum of squares over distinct slot sets is
the indicated coefficient.

By the first identity the nonzero coefficients have consecutive
support on their parity lattice, and are log concave there.
For an elementary proof, after removing monomial factors write
the coefficients in powers of $t^2$. A convolution
$b_i=u a_i+v a_{i-1}$ with $u,v\ge0$ preserves log concavity
and absence of internal zeros. In $b_i^2-b_{i-1}b_{i+1}$ the
mixed term is $uv(a_i a_{i-1}-a_{i-2}a_{i+1})\ge0$ by the
decreasing adjacent ratios, with the same bound at the endpoints.
It follows that each $z_j z_{2k-j}$ is at most the central
product on the parity lattice. At most $k+1$ indices in
$[0,2k]$ have the required parity. The central term or terms
are present whenever the convolution is nonzero. This proves
(2). Log concavity is used at **fixed links**. It need not
hold after summing over gauge fields.

## 2. A signed word and a Borel multiplier

Let $d\mu$ be any positive gauge weight, including the real
scalar compensation of [Undivided pair](undivided-pair.md) if
desired. Let $\mathcal A(U)$ be a coefficient vector on the
increasing slot sets, allowed to be Borel and link dependent.
On a region of fixed parity $p-m\bmod 2$ write $Z_i(Y)$ for
$\int Y z_i\,d\mu$ there. For $Y\ge0$ with
$\|\mathcal A(U)\|_2\le Y(U)$, (2) gives
\[
 \int |\mathcal A\cdot T_{2k}|\,d\mu
      \ \le\ \sqrt{(k+1)Z_{k-\delta}(Y) Z_{k+\delta}(Y)} .           \tag{3}
\]
Use Cauchy–Schwarz first on the exterior coordinates and then
on the gauge space. If both parities occur, sum these two
bounds. In particular the integrals of the **norms** of the
word vectors obey (3) with $Y=1$. The coefficient vector can
include all permutations, profile factors, projections, tails
of kernels and site sums. Centered repeated slots anticommute
and duplicate indices vanish. Ordinary physical words must
first include their contact deletions in the conversion.

At $p-m$ even the five cases $2k=0,2,4,6,8$ use respectively
\[
   Z_0,\qquad \sqrt{2 Z_0 Z_2},\qquad \sqrt3 Z_2,\qquad
   2\sqrt{Z_2 Z_4},\qquad \sqrt5 Z_4                              \tag{4}
\]
for $Y=1$. Only three real mass coefficients enter. They
include **every** index, with the specified parity, and all
coincidences. In particular $Z_4$ is not the leading coefficient
in the charge-two sector alone.

## 3. The empty complement of a current shell

Use the periodic auxiliary torus and the measurements of
[Square shell (1)](square-shell.md). Here we count microscopic
slots in the error when transferring a current divergence.
The following refinement of the free span in
[Low words §2](low-words.md) is useful. At dimension $11/2$
we can choose the odd columns with **at most seven** raw
centered slots in each word, even allowing the low fields to
mix with all others of the same parity through their dimension.

Indeed, at dimension five the two-letter cases of
[Generation, Lemma 5](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md)
use $7/2$ with $9/2$, or $3$ with $4$. They cost at most
$1+3$ or $2+2$ slots by [Fields (4)](../overlap_adjoint_20261205/overlap_fields_all_dimensions_dec25.md).
For the three-letter term $FXX$ use one $F\cdot X$ at a nonzero
shape displacement and one alternating-color triple $XXX$ at
zero. In dimension five exactly one line contracts. There is
no $F$ contraction. At a fixed nonzero displacement choose
the $X$ in the first factor to induce a nonzero functional
on the four gluino spin components. The map of the triple
to the remaining two spin indices is contraction by this
functional on $\operatorname{Sym}^3\mathbb C^4$, up to a nonzero
factor. This is onto $\operatorname{Sym}^2\mathbb C^4$ by
integration of quadratic polynomials in one coordinate.
The symmetry of the two surviving indices is exactly the
one imposed by the color epsilon and the Grassmann sign.
The curvature component is arbitrary. This also costs $1+3$.
Total derivatives of fields through four use no more slots.
At $11/2$ a product in Generation has one even and one odd
input, the former costing at most four by the preceding
argument and the latter at most three. The free coefficient
extraction by separated shapes in Low words preserves this
count. The low bare lifts may contain the scalar and lower
stencils but cannot increase it.

The divergence has odd weight bound $9/2$. By
[Field equations (1)–(5)](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md)
a gluino equation at this bound has an even open factor of
weight at most two, hence no gluino slot. A gauge equation
has an odd open factor of weight at most $3/2$, hence just
one gluino slot. The summation-by-parts row is identically
zero. In the exact integration by parts, an external deletion
from the gluino equation removes one spectator slot. For a
gauge equation a derivative of the gauge stencil of a distant
spectator is zero. The remaining first deletion has one
replacement slot from $\dot D X$ and the second deletion
has none. This leaves at most $7+1=8$ slots in every term.
All internal deletions, differentiated transports and the
force are included on the equation side of the identity.

At a fixed resolution and physical buffer $\Delta>0$, each
surviving coefficient thus has a distant $D$ or $\dot D$ end
as in [Both deletions §4](../overlap_adjoint_20261205/overlap_composite_contacts_dec25.md).
Using its gapped overlap kernel estimate, the norm of the
collected coefficient vector is at most
$C a_N^{-C} e^{-c\Delta/a_N}$, since the slot count, number
of offsets and number of profile sums are fixed, and the
bare columns and equation coefficients have at most polynomial
growth there. The gauge action derivative never appears as a
separately estimated logarithmic derivative. Therefore (4)
kills all these contacts provided
\[
     \log(1+Z_0+Z_2+Z_4)=o(1/a_N)                                  \tag{5}
\]
for the compensated measure on the chosen geometry with
even $p-m$. On a geometry with odd $p-m$ also include
$Z_1,Z_3,Z_5$ for that part. The buffer is fixed **before**
taking the cutoff limit and may depend on the interior level.
The conclusion concerns the actual equation part of the
divergence. Decay of its residual after field matching is
a separate estimate.

## 4. Verifying the required growth with the increasing schedule

Use the undivided compensated terminal upper bound, and on the
auxiliary geometry the unmarked bounds and absolute single-step
insertion estimates used in
[Functional §2](../mass_gap_20261227/gap_periodic_functional_dec27.md),
with [Products (7)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md).
Only insertions of the constant bare mass are needed here. In
particular this step does not use the older fixed block ratio,
a mass derivative of a fit, or any bound at positive residual mass.
Under those hypotheses for each fixed $K$ and fixed auxiliary side
one has
\[
    \log(1+\textstyle\sum_{d=0}^K Z_d)
                \le C_K(1+\log(a_0/a_N))^2 .                        \tag{6}
\]
Here the coefficients can be taken over all parities, which also
bounds each restricted coefficient by positivity.

Give every line the same indeterminate in the occupation polynomial.
Its source is the exponential of the sum of the complete-line
insertions times this indeterminate, since each even line commutes
and has square zero. Use the centered source convention of Square.
This implements the bare polynomial of (1) including all repeated
sites, with zero initial multiple entries in the **exponent**.
Polarize by $d\le K$ distinct nilpotent variables of degree one
in this source and divide the final full coefficient by $d!$.
There are no imposed contact counterterms. At a root the bare
cost is bounded by $C h_N^2$ with only finitely many lines, since
the slots are not divided by the slot weight. This is at most a
fixed power of $1+a_0/a_N$ by the schedule.

Write $A_s(I)$ for the absolute rooted costs on a nonempty
label set $I$, including extracted scalars for the individual
step only. With $L_i=a_{i-1}/a_i$ and $M_{0,i}=a_0/a_i$
use
\[
 D_s=\max(1,\max_{1\le |I|\le K} A_s(I)^{1/|I|}).
\]
For a single occurrence pay the entire child count and the
one-step cost before moment cancellation. For a partition with
$q\ge2$ parts, (7) of Products costs at most
$p_s^{q-1}D_{s+1}^{|I|}$. The number of partitions is bounded
at fixed $K$. Consequently
\[
       D_s\le C_K(1+B_s+p_s)^K D_{s+1}.
\]
In this estimate one can include any fixed additional powers
of $L_{s+1}$ in $B_s$. The delay of
[Integration §1](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md)
used in Functional §5 gives
$\log(1+B_s+p_s)\le C(1+\log M_{0,s+1})$ on these fixed
orders. Since $L_i\ge3$, the sum over steps is at most
$C(1+\log M_{0,N})^2$. A scalar can additionally be summed over
at most $C M_{0,s}^4$ sites on each step. Accumulated scalars
enter the answer only through a polynomial of degree at most
$K$ after removing the common unmarked factor. The same is
true of the terminal marked arrays under the fixed terminal
absolute bound. This proves (6), which suffices in (5).

In particular the full distant-contact error is exponentially
small at the fixed buffer under these increasing-schedule
estimates. The calculation gives no smallness for a collision
of the current with its **own** insertion. No lower bound for
a chiral condensate or an auxiliary vacuum follows from (6).

[Finite checks](test_np_mass_minors.py) enumerate complex
occupations and the separate quaternionic probabilities, including
exact zero modes of both signs, and test the two central bounds.
