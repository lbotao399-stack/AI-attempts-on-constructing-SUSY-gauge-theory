# The separated coefficient of the ordered Ward contact

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Use the regulator and input tree of [the finite calculation](index-contact.md).
Independent review pending.

We sharpen [the comparison in two windows](local-contact.md). Write
$F_a(f,g)$ for the mass pair and $T_a(f,g)$ for the pair with the first
mark replaced by the normalized ordered contact (1) there, both on
$\nu=-4$. Use $f=u^2$, $u$ real smooth, $g\ge0$ smooth, and disjoint
supports at fixed physical distance. Keep the same calibration $z_N$,
the massless denominator, the bare clover and the odd link variation.

**Result under the original marked estimates.** With the original
fixed-ratio schedule at fixed physical period $d$,
\[
 |T_a(f,g)-F_a(f,g)|\le C_{d,f,g}
 \left(t_N+a^2+e^{-c/a}(1+a^{-4})\right),\qquad
 t_N=x_N^{-1/2}\exp((\log\log x_N)^2).                              \tag{1}
\]
In particular the additive error tends to zero before any volume limit.
The relative coefficient of the bare half difference in (1) of
[the finite calculation](index-contact.md) is $-3g_{\rm bare}^2$
with this normalization, in the sense of (1) after dividing it by
$-3g_{\rm bare}^2$. No division by the limiting mass correlation occurs.

The input in §1 is the linear and connected marked estimates and terminal
bound of [the AP hierarchy, item 3](../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md),
including their hypotheses and the charged matrix estimate of
[Running witness, Lemma 1](../overlap_adjoint_20261205/overlap_running_witness_dec25.md).
We spell out the extra mark and the uniformity in its birth level. In
particular a vacuum plaquette moment alone would not suffice. The
operator estimate in §2 is deterministic.

## 1. A curvature bound in the saturated pair

For a plaquette at any fixed lattice offset from $x$, in any fixed
orientation, put $b_x=2-\operatorname{Tr}U_p=\|1-U_p\|^2$. Write
$F_a(bf,g)$ with the multiplier **inside** the link integral. Then
\[
             0\le F_a(bf,g)\le C_{d,f,g} t_N^2 .                    \tag{2}
\]
The same statement holds with any smooth nonnegative buffered test
still separated from $g$. Constants can depend on a fixed finite set
of offsets. We give details because $b$ and the zero-mode insertion
are correlated.

### Bare input

Adjoin the single centered stencil
\[
       \frac{b_x}{t_N^2}\,\frac{X_x^T C P_- X_x}{2h_N^2}
\]
at the microscopic level, with the usual ordered $X$ slots. Here $h_N$
is the microscopic slot unit of [Matching (1)](../overlap_adjoint_20261205/overlap_current_comparison_matching_dec26.md).
The multiplier is a gauge singlet with one finite support. On the good
part of [Startup §1](../overlap_adjoint_20261205/overlap_occupied_startup_dec24.md)
the plaquette chord is at most $t_N$. Its square is a constant times
the squared Hilbert–Schmidt norm of $1-U_p$. In the six-derivative
norm of [Components §1](../overlap_adjoint_20261205/overlap_occupied_components_dec24.md)
each differentiated factor costs $C t_N$ or less by the fixed offset.
Thus the normalized multiplier costs a constant including all six
derivatives. On the complementary support it costs at most $4/t_N^2$
in value. Assign the first incident failed site as in
[Insertions §2](../overlap_adjoint_20261205/overlap_division_insertions_dec24.md).
The one compulsory gain $e^{-c S_{x_N}^2}$ pays this and any fixed
power of the cover size. There are just two labels. The regular coefficient
has charge two modulo four with its two slots. It has no empty term.

These are precisely the regular and exceptional costs for a marked
coefficient in [Local §1](../overlap_adjoint_20261205/overlap_division_local_dec24.md).
At the first step the two raw slots use the same third list as the bare
pair. The two-open-slot bound is unchanged after multiplication by a
bounded coefficient in this norm. The contracted term has the two-slot
send estimate, and every derivative on the multiplier uses the regular
bound just proved. The failed piece uses the value bound, before
cancellations. Thus the first line of
[Linear (1)](../overlap_adjoint_20261205/overlap_division_linear_dec24.md)
and [Connected (2)–(3)](../overlap_adjoint_20261205/overlap_division_connected_dec24.md)
apply at birth with a fixed constant. No small *regenerated reading*
of the new stencil is presumed on this first step.

### Propagation of the new linear coefficient

Put
\[
 b_s^*=a_s^4 L^{3s}/\prod_{j<s}\lambda_j,\qquad
 b_s^*/b_{s+1}^*=L\lambda_s ,
\]
where the $\lambda_s$ are the mass eigenvalues of Running witness.
At the microscopic end $b_N^*/h_N^2=z_N$. Start the new stencil with
coefficient $b_N^*$ and the profile evaluated at its anchor. Let $G_s$
be its linear nonscalar array, before label radii. At the first output,
$s=N-1$, its norm per parent is at most $C L b_N^*$ by summing the
$L^4$ children. At each such output split
\[
 G_s=D_s q_s+R_s,\qquad q_s=P_3^{\rm c}G_s .
\]
Use the original profile columns $D_s$ of
[Tests (4)–(5)](../overlap_adjoint_20261205/overlap_division_tests_dec24.md).
The reading evaluates the test on the constant one. Its value is
independent of the root by the same translated-cell argument as
[Inverse (1)](../overlap_adjoint_20261205/overlap_division_inverse_dec24.md),
since the extra offset and orientation are translated with the root.
The profile itself remains an argument of the array. Charge modulo four
keeps $q_s$ in the two charged coordinates. No spin invariance of the
selected plaquette is required.

The original columns satisfy $\mathcal T_s D_{s+1}=L^4 D_s M_s$.
On the complement apply Tests (3) at each child, then subtract the
new reading with the bounded column. Thus
\[
 q_s=L^4 M_s q_{s+1}+r_s,\qquad
 \|r_s\|+\|R_s\|\le C L^{1-\nu_0}\|R_{s+1}\|,\qquad \nu_0=9/10 .
\]
Here $\nu_0$ is the test-scale exponent, unrelated to the index.
Divide by $b_s^*$. The complement contracts by at most
$(4C/3)L^{-\nu_0}<1/2$ with the large-block choice of the marked
estimates. On the reading the matrices are $L^3 M_s/\lambda_s$.
Their **ordered products over every interval** are bounded by
Running witness (2). Summing the contracted errors gives
\[
                 \|G_s\|\le C b_s^*
\]
uniformly. This use of the two-dimensional charged block avoids
accumulating a fixed loss at every step. The same bound holds for
the ordinary second mass label. In particular with the radii of
[Collision (1)](../overlap_adjoint_20261205/overlap_division_collision_dec24.md)
the two linear costs are bounded by $C r L^{-59s/100}$, since
$\lambda_s^{-1}\le4/3\le L^{1/100}$.

### Pair and terminal estimate

At degree two the product term of Connected (2) is bounded by
$C p_s r^2 L^{-118(s+1)/100}$, with $p_s\le P L^{s/100}$.
Apply Collision (4) to this forcing, using the original six pair
columns to remove its reading. Nothing changes in the linear
complement or in the reverse recursion (6) of that proof. In detail
the degree-two remainder contracts by $C L^{1-\nu_0-2\alpha}$
with $\alpha=2/5$, and the forcing is smaller than the
$Cr^2 L^{-17s/100}$ used in Collision (5). The removed readings
therefore satisfy (5) there. The reverse lift (7) costs at most
$L^{-(1-1/100-2\alpha)(s-t)}$ per descendant in the radii norm
for a reading at level $t<s$. Since $1-1/100-2\alpha>2/25$,
the same $O(r^2 L^{-2s/25})$ bound holds for the lift.
Both labels square to zero, so there are no higher terms.

The lifted quadratic change at birth vanishes for disjoint profiles.
So does the scalar Taylor subtraction, by
[Scalar §2](../overlap_adjoint_20261205/overlap_division_scalar_dec24.md).
The one-label scalar cancels from the mixed logarithmic coefficient.
The two separate singleton expectations vanish by charge. The
degree-two scalar remainder and terminal bound of Scalar (5),(7)
now give a constant at fixed period for that mixed coefficient.
By [the sector projection](signed-charge.md) this coefficient is
$F_a(bf,g)/t_N^2$ exactly. Quaternionic saturation gives its sign.
This proves (2) under the stated inputs.

## 2. Replacing the global Wilson gap by the local curvature

Use $W_\mu=1-(T_\mu+T_\mu^*)/2$, $B_\mu=T_\mu-1$,
$S_\mu=(T_\mu-T_\mu^*)/2$ and $W=\sum W_\mu$. Here $S_\mu$ denotes a
difference, not a current. Let $d_x$ be the maximum adjoint plaquette
defect $\|1-\operatorname{Ad}U_p\|$ within graph distance four of $x$,
including all orientations. Thus $d_x\le1/60$. We claim
\[
                   H^2\ge 1-30d,\qquad |H|\ge1-30d                 \tag{3}
\]
with $d$ a multiplication operator. This version keeps the defect local.

Indeed the Hermitian square is the identity plus the sum over the six
unordered planes $\mu,\sigma$ of
\[
 \{W_\mu,W_\sigma\}
 +\gamma_\sigma[W_\mu,S_\sigma]+\gamma_\mu[W_\sigma,S_\mu]
 -\gamma_\mu\gamma_\sigma[S_\mu,S_\sigma].
\]
This follows by squaring $H_0=W-1+\sum\gamma_\mu S_\mu$ as $H_0^*H_0$,
using $W_\mu^2-2W_\mu=S_\mu^2$.
An elementary shift commutator is a two-link transport times one
plaquette defect. In a quadratic form the absolute contribution of
such a term with a unitary spin factor is at most $\langle d\rangle$,
where $\langle d\rangle=\sum_x d_x|\psi_x|^2$. Use twice the product
bounded by the sum of squares at the endpoints. This still holds with
one additional unit shift on either side since the same plaquette lies
within the chosen radius at both ends. Each of the last three displayed
terms has coefficients of absolute sum at most one in that expansion.

For the first term use
\[
 \{W_\mu,W_\sigma\}=B_\mu^* W_\sigma B_\mu+
 \tfrac12 B_\mu^*[B_\mu,W_\sigma]
 +\tfrac12 [W_\sigma,B_\mu^*] B_\mu .
\]
The first summand is positive. The other two together cost at most
$2\langle d\rangle$ by the same argument. This gives $6(2+3)=30$.
Monotonicity of the operator square root on positive matrices and
$\sqrt{1-30d}\ge1-30d$ prove the second inequality. Equivalently
integrate the resolvent order for $A(A+t)^{-1}$ against
$t^{-1/2}dt/\pi$. The AP signs around elementary loops multiply to one.

## 3. The limit

Repeat [the proof of the buffered estimate](local-contact.md) with
(3) on $u\psi$. The ideal neighbor part differs from $f$ in compressed
form by at most
\[
 C f d+C a^2 h+C e^{-c/a}1 .
\]
Here and below absolute bounds on a Hermitian form mean both orders.
For the clover part use the actual fundamental plaquette defect on each
term of (3) of [the finite calculation](index-contact.md). Splitting
the endpoint product by the sum of squares bounds it by $C h\,d'$
with $d'$ the maximum fundamental defect in the same fixed neighborhood
(enlarge by two if needed). We have $d\le2d'$ and $(d')^2\le\sum_p b_p$
over a fixed finite list of offsets.

The mixed determinant with the second mark fixed is a positive linear
functional on compressed Hermitian matrices. For scalar multipliers
it gives a positive measure on gauge fields and first sites, even
after multiplication by the calibration. Thus
\[
 F_a(hd',g)^2\le F_a(h,g)\, F_a(h(d')^2,g)
                   \le C_{d,h,g} t_N^2
\]
by (2) and the ordinary separated bound. Use (3) of
[the buffered calculation](local-contact.md) for the exponentially
small term. This proves (1).

Even with all the input estimates, (1) compares two quantities that
could both vanish. There is no inference from the fixed-link inequality
to a positive limiting vacuum density. It computes one ordered contact,
leaving the normalized current combination, the other variations and
the nonzero value of the physical signed channel as distinct questions.
