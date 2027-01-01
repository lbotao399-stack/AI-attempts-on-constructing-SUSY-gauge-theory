# Curl and the chiral ring on the corrected separated fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E15.2 and E16.2 upstream.
Li Botao, operator. OpenAI Codex GPT-6, 1 January 2027.
Input main **c0acad9ce14bbab6b79b84128e6fcccfd19fa138**. No grade change.

**Claim.** On the corrected physical source under the local estimates in §1,
[Curl (2)–(3)](overlap_curl_identity_dec27.md) and
[Ring, Theorems 1 and 2](overlap_chiral_ring_relation_dec27.md) hold before
choosing the numerical Ward counterterms. In the sector of left spin zero,
right weight zero, charge zero modulo four through dimension six, the
incoming $q$ rank is **nine**, the outgoing rank **fifteen**. The free
incoming rank is eight. The extra rank is obtained by a shell calculation
on the actual quotient. Neither a value nor nonvanishing of the separated
chiral pair is used. No spectral threshold is used.

## 1. Keep one carrier through all finite-dimensional comparisons

Use massless SU(2) adjoint Majorana half-overlap, periodic gauge links,
four AP spin axes, zero angle and trivial imposed center. Keep the
orientation, collar, positive exponent, all saturations and the original
signed normalization. Use the same selected cutoff limits at each period,
then the selected period limit, the almost-every-coupling qualification and
$e=0$ of [Vacuum, Theorem 1](overlap_vacuum_energy_zero_dec26.md)
with its [common-zero correction](vacuum_pressure_common_zeros.md).
All estimates here use this physical A law, including when testing operators
which are later used in the comparison with P.

Here are the analytic inputs used, with the original November hypotheses
and their adjoint extensions as specified in those sources.

* Use the [corrected fixed-weight products](../actual_corrected_high_products_joint_sources_20261231/higher-fixed-weight-Products-and-residual.md)
  §§1–5 and [actual null spaces](../actual_corrected_high_products_joint_sources_20261231/higher-Breaking-FieldEq-reference-and-contacts.md)
  §5. The centered quotient $\mathcal Q_{\bar w}$ is tested on separated
  words of this law. It includes test derivatives in total weight. By
  [Symmetry §§1, 8](overlap_schedule_symmetry_dec26.md) and the
  [corrected charge matrices §§1–3](../actual_corrected_common_gap_original_antecedents_20261231/original-all-high-Symmetry-thin-charge-matrix.md)
  the separated Ward derivations, rotations, charge modulo four, convergence
  of null spaces and normalized free actions apply at every fixed weight.
* Use [actual current matching §10](../actual_E09_E11_E13_source_confluence_20261231/corrected-E09-E11-current-source-conjunction.md)
  and the massless argument of the [anomaly comparison §§1–3](../actual_D01_2_corrected_positive_residual_revalidation_20261231/corrected-weak-anomaly-gamma-trace-and-running-current-ratio.md).
  The required coefficient is $\bar r\ne0$ in
  [Algebra (17), (33)](overlap_supercharge_algebra_dec25.md). In particular
  the contradiction in Algebra (30)–(31) concerns the *opposite*-chirality
  running pair. If the trace vanished, the scaled two-by-two bilinear
  response would be a polynomial of degree at most two in
  $t=\log(1/r)$ plus $O(e^{-13t/5})$, since the sum of the two commuting
  square-zero parts has cube zero. Every entry tends to zero, killing the
  polynomial, while $t^2$ times the mixed entry has strictly positive limit
  by [Running (19)](overlap_running_witness_dec25.md) and
  [the corrected six-field comparison](../actual_corrected_high_products_joint_sources_20261231/D05-fixed-six-paired-running-short.md).
  This does not use the same-chirality coefficient sought in Nonvanishing.
* Use [corrected clustering of short products §§1–2](../actual_corrected_common_gap_original_antecedents_20261231/original-high-Expansion-and-spatial-EnergyNorm.md)
  and [the same-family expansion](corrected_ward_energy_jan01.md)
  in the forms of [Expansion, Theorems 1–3](overlap_schedule_expansion_dec27.md).
  Crucially its (3) includes the graph with no lines, and the error in
  the free coefficient is $P_q^C R^{-1/2}$ on **unit thin inputs**.
  This uses the actual corrected flat-window estimate and the paid
  exceptional seeds in the same reading. A bound on the separated
  remainder alone would leave the rank argument below unsupported.

Use $q=\bar{\mathsf Q}_-$, $q'=\bar{\mathsf Q}_+$ and the derivatives
$p_\alpha,d_\alpha$ of Curl (1). The scale index in $I_q$ is unrelated
to the charge. For any finite calculation choose one reference level
covering the largest weight, including the tests after acting by $q$.
The inclusion of lower weights commutes with this change by the triangular
rule in Symmetry §1. Through each weight take representatives by extending
a complement to $\mathcal N^0$ successively in the weight filtration.
This works because the lower null space is the intersection with the
lower filtration. In a basis for this fixed complement the projection
along $I_q^{-1}\mathcal N$ tends to the projection along $\mathcal N^0$
by continuity of inversion at the invertible limiting block matrix.
The same argument for each lower weight gives compatible bounded
projections. This avoids using an arbitrary larger-space lift of a
lower-weight vector.

With $M=a_0/a_q$, $a_0=1$, $\epsilon=1/100$ and $\widehat V=I_q^{-1}V$
in these coordinates, the pertinent bounds are
$$
 |\widehat V|\le C M^{\bar w-4+2\epsilon}|V|,\qquad
 |(I_q u)_{w,\beta}|\le C M^{4-w-|\beta|+2\epsilon}|u|.
$$
The second is on the representative before taking its quotient.
The extra $M^{-|\beta|}$ comes from the scaled differentiated test,
as in Curl (7). The corrected matrix of $q$ multiplied by
$M^{-1/2}e^{i\vartheta_q}$ tends to $q^0$, that of $\mathsf Q_\alpha$
with the conjugate phase tends to $\mathsf Q_\alpha^0$. No convergence of
the phases is required. Exponentiation on bounded angle intervals and
integration on the compact groups give convergence of the conjugated
sector projections. Charge commutes with $I_q$ because each Wick
pair removed is neutral, and the lifts, ordered transport and projection
onto the actual readings preserve the charge. The character argument of
Symmetry, Theorem 3(c) therefore works with the charge included.

## 2. One thin-shell estimate, including derivative terms

Use the radial $\chi,\theta$ and separated shell $\mathcal S_g(E,V)$
of Ring (6), with $g$ holomorphic homogeneous of degree $m$. Expand
$g(z(x-y))$ around the common integration center into products of
profiles. The differentiated cutoff contributes $M$, the polynomial
$M^{-m}$, the $\mathsf Q$ action at most $CM^{1/2}$ in thin units.
Factor out
$\lambda_q=M^{3/2-m}|\widehat E||\widehat V|$ for nonzero inputs.
An external profile $f$ at the inner point contributes, at Taylor
multi-index $\gamma$, $M^{-|\gamma|}\partial^\gamma f$ at the center
times the corresponding fixed profile moment. Test derivatives in the
input act on the whole rescaled Taylor product, including its monomial
and its cutoff. By Leibniz every derivative of the monomial lowers
its degree in the divided variable only. The scale factors of the
input derivatives have already been included in the thin coordinates.
For output budget
$t$ in the required parity, use Expansion (3) at
$t-|\gamma|$ **before** integration in the center. Below the minimum
$w_0$ use the empty subtraction of order $w_0-1$. The normalized error
beside each fixed separated word is at most
$$
 C_{f,W}\lambda_q M^4 M^{-|\gamma|}
    M^{-\max(w_0,t-|\gamma|+1)+3\epsilon}
 \le C_{f,W}\lambda_q M^{3-t+3\epsilon}.
$$
A coarser prescription tuning at $t$ once and then dropping the last
thin coefficient on a differentiated profile is unsafe. A retained
thin column of weight $9/2$ can have a fixed component of weight $7/2$.

To control the Taylor tail continue past $t$ to any fixed order $L$.
After extracting $M^{-L-1}$ the remainder profiles are bounded in
every fixed smooth norm on the same supports by the integral Taylor
formula. Even the empty subtraction suffices for these terms. For
smooth profiles the uniformity follows also by the uniform boundedness
principle on the two fixed compact test spaces applied to the scaled
bilinear remainders of the empty subtraction, using a finite input basis.
Indeed pointwise boundedness gives equicontinuity first in the second
test for fixed first test. The closed sets where the resulting bounds
hold with a fixed integer constant and derivative order cover the first
Fréchet space, so one has interior by Baire. Taking differences gives
the joint seminorm bound. The center can be included in the supremum
by the uniformity in Expansion §§4–5.

Take the output bump of integral one with moments zero through an
integer $L>2t+4$. The center integration against the profile replaces
$\partial^\gamma f$ by its convolution with this scaled bump. The
difference in each fixed $C^k$ norm is $O_f(M^{-L-1})$. The undifferentiated
thin coefficient costs at most $CP_q^C M^{4-w_0+2\epsilon}$ in fixed
coordinates, which makes this error smaller than $M^{3-t+3\epsilon}$.
Thus the output is $\lambda_q I_q v_q$ with $v_q$ bounded and tending,
along convergent normalized input and phase subsequences, to the free
Wick shell through total weight $t$. The limit includes **all** allowed
graphs. For the shell at $t=\bar w_E+\bar w_V-5/2-m$, homogeneous inputs
of full weights have no term without lines through $t$, because its
lowest possible weight is $\bar w_E+\bar w_V+1/2$.

If $qV=0$ and $E=qT$, moving $q$ through the first $\mathsf Q$ gives
$-\mathsf Q q+\mathfrak c\,d$. The latter term integrates to zero
since $d_1d_2\chi=d_2d_1\chi$ and $d_\alpha g=0$. Therefore
$\mathcal S_g(E,V)=-q\mathcal S_g(T,V)$. In the Ward pairing
$\omega((qA)W)=-(-1)^{|A|}\omega(A\,qW)$, the sign occurs twice
when replacing $A$ by its tuned coefficient. The number drops out
since $\omega(qW)=0$. For a fixed $E$ whose sector is absent one
weight lower, projection removes all the lower components in
$I_q\widehat E$. Consequently
$$
 \frac{|\widehat T|}{|\widehat E|}
 \le C M^{\bar w_E-1/2-4+2\epsilon} M^{4-\bar w_E+2\epsilon}
 = C M^{-1/2+4\epsilon}.
$$
Use the preceding estimate also at $t-1/2$ on the primitive. Take a
fixed finite spanning family of tests on $\mathcal Q_t^*$, then apply
$I_q^{-1}$. The normalized distance from $v_q$ to the moving image of
$q$ is at most
$$
 C M^{t-4+2\epsilon}
 \left(M^{3-t+3\epsilon}
       + M^{-1/2+4\epsilon} M^{3-t+1/2+3\epsilon}\right)
 \le C' M^{-91/100}.
$$
When $t-1/2$ is below the lowest dimension the primitive output is
empty. This argument uses a bounded inverse of the **fixed** detector
matrix, never an inverse of a possibly vanishing singular value of the
running $q$ matrix. The projected limiting output belongs to the limit
of the corresponding projected images.

## 3. The interacting curl

Algebra (33) gives $p_\beta\varphi=q\mathsf a_\beta$ with
$\mathsf a_\beta=3\bar J_{\beta++}/(2\bar r\mathfrak c\epsilon_{-+})$.
Let $C=p_1\mathsf a_2-p_2\mathsf a_1$. Use $B=q'\chi$ for the highest
weight $\chi$ of type $(0,3/2)$ through dimension $7/2$. Its free
$q'$ image is nonzero, and the left scalar of right weight two
through dimension four is a single line, absent at three.

Suppose $qB=0$. Use the separated integrals of Curl §3. For the odd
$K=(d_1\chi_z)\mathsf Q_2B-(d_2\chi_z)\mathsf Q_1B$ (here $\chi_z$
is the cutoff), the term $K q\mathsf a_i=-q(K\mathsf a_i)+(qK)\mathsf a_i$
has zero integrated second term by the same $d$ cancellation. Moving the
derivative on $\theta_z$ to the center and then the shell gives the
positive term with
$q\mathsf Q_1\mathsf Q_2B=\mathfrak c(d_1\mathsf Q_2B-d_2\mathsf Q_1B)$.
Thus $m\mathcal A_{m-1}(f)=\mathcal A_m(p_i f)+q\mathcal U_m(f)$.
Two steps yield
$$
 \mathcal A_0(f)=\tfrac12\mathcal A_2(p_i^2 f)
              +q(\mathcal U_1(f)+\tfrac12\mathcal U_2(p_i f)).
$$
For $\mathcal A_m$ the prefactor in §2 is at most
$CM^{1/2-m+4\epsilon}$ at $t=9/2$. For either term of $\mathcal U_m$
it is bounded by $CM^{1-m+4\epsilon}$ at $t=4$, since the two
input weights sum to eight, including the charges already applied.
Thus the errors are $O(M^{-1-m+7\epsilon})$ and $O(M^{-m+7\epsilon})$.
The largest coefficient of $\mathcal A_2$ costs
$CM^{1/2-2+4\epsilon+4-7/2+2\epsilon}$, and the weight-four part of
$\mathcal U_2$ costs $CM^{-1+6\epsilon}$. Its weight-three part on
$p_i f$ fits weight four. The projection of the tuned $\mathcal A_0$
onto left scalars of right weight $3/2$ therefore costs at most
$CM^{-1+7\epsilon}$, since the projected primitive lies on the $B$ line.

By the same projection bound at weight four, $|\widehat B|\ge cM^{-2\epsilon}$,
and $|\widehat\varphi|\ge c M^{-1-2\epsilon}$. The normalized free shell
of $B,\varphi$ has just one contraction and its first Taylor coefficient
is nonzero by Curl (12)–(13). In fact the contracted derivatives are
$(d_1\widetilde\chi)p_2p_\alpha s^{-1}-(d_2\widetilde\chi)p_1p_\alpha s^{-1}$.
Pairing with $z_\beta$ moves $d$ off the cutoff since $d z_\beta=0$.
In the displayed difference, if
$(d_1p_2-d_2p_1)s^{-1}=c\,\delta_0$ with the original nonzero
fundamental-solution coefficient, the first moment is
$-c\langle p_\alpha\delta_0,\widetilde\chi z_\beta\rangle
=+c\,\delta_{\alpha\beta}$ because $\widetilde\chi=1$ near zero. The $y_\beta$
moments vanish by right weight. This leaves
$\operatorname{tr}(\lambda_2p_1 b-\lambda_1p_2 b)$, $b=\bar F_{++}$,
up to the fixed free contraction factor, a nonzero free jet. The
projected physical coefficient thus has lower bound
$$
 cM^{3/2}M^{-2\epsilon}M^{-1-2\epsilon}M^{-1/2-2\epsilon}
     =cM^{-6\epsilon}.
$$
Here the last factor uses the inverse bound at $9/2$. This contradicts
the upper estimate and shows $qB\ne0$.

As in Curl (4), the highest vector $3q\chi-q'\Sigma_-\chi=\kappa R^-$
uses the unique type $(0,1)$, $R^-=p_1R_{2+}-p_2R_{1+}$. Its raising
variation is zero since $\Sigma_+\Sigma_-\chi=3\chi$. The derivative
of the free leading $\bar J_{\beta++}$ gives the same nonzero curl.
Since $q'R^-=-2\bar r\mathfrak c\epsilon_{-+}C/3$, one has
$-3qB=\kappa q'R^-$, $\kappa\ne0$ and
$$
 B_*=\frac{9 B}{2\kappa\bar r\mathfrak c\epsilon_{-+}},\qquad qB_*=C .
$$
The arbitrary scale of $\chi$ cancels. This is the original primitive
with its normalization fixed by the current.


## 4. Closed shells and the filtered rank

Free jets on the equations are the bidegree modules in Ring §3.
Multiplication by the minus dotted variable pairs $\bar\lambda$ with
$\bar F$ and $F$ with one derivative of $\lambda$. A homotopy taking
each paired target to its source and extended by graded Leibniz has
anticommutator with $q^0$ equal to the number of paired letters. Divide
on each positive count. This lowers weight by $1/2$, commutes with
color contraction and gives the filtered cohomology represented by
the symmetric $p$ jets of $\lambda_\alpha=p_\alpha c$ and $b$.
For a left spin, right weight and charge use the order $(j;n;c)$ of
Ring §1, distinguishing the charge entry from the jet symbol $c$.

In particular $C$ is in $(0;3/2;1)$, absent one weight lower even
though the opposite-charge $\chi$ has the same rotation type.
Its normalized limit is the free curl direction. For a closed second
input, the quadratic shell of $C$ in §2 takes the output back to the
input weight. In the free cohomology its action is a nonzero common
multiple of the prolonged vector field $(p_\alpha g)p^\alpha$.
Here are the sign and truncation checks needed for this assertion.

* In the Wick expansion $\mathsf Q_\delta^0$ replaces one $\lambda$
  or one $b$. The two contractions obey
  $\langle\mathsf Q_\delta^0\lambda(x)b(y)\rangle
  =-\langle\mathsf Q_\delta^0 b(y)\lambda(x)\rangle$ by the odd sign
  moving the second field across $\lambda$. For $C^0$ the second
  variation also crosses the first odd letter. For additional
  derivatives on the contracted letters the sign from the second
  argument occurs twice, once from the difference and once from
  differentiating the fundamental-solution delta. Thus the sign of
  each first-argument derivative is minus. In the brackets of
  Ring (10) the replacements are $c\mapsto\mathcal E_b(gC^0)$ and
  $b\mapsto-\mathcal E_c(gC^0)$. Inserting
  $C^0=\operatorname{tr}(p_\alpha c\,p^\alpha b)$ gives
  $-p^\alpha(gp_\alpha c)=(p_\alpha g)p^\alpha c$ and
  $p_\alpha(gp^\alpha b)=(p_\alpha g)p^\alpha b$.
* The projected free shell commutes with passage to cohomology:
  if the second input is exact, moving $q^0$ back across the first
  one as in §2 gives an exact result with primitive cut off $1/2$
  lower. Wick expansion on these separated profiles commutes with
  the free derivation by invariance of the contractions. Truncation
  commutes with it with this shift because $q^0$ raises homogeneous
  weight by exactly $1/2$.
* A normalized limit at a fixed top may be inhomogeneous. For each
  homogeneous free class the integer free charge $k$ and right weight
  $n$ fix its weight to $2n+3k/2$, letter by letter. The quadratic
  shell preserves both. Its component in that weight uses just the
  holomorphic Taylor terms of Ring (12), since a complementary variable
  requires one additional holomorphic variable and costs two weights.
  All other components, including any surviving graph without lines,
  are closed of a different weight and hence exact. Integer charge
  here is used only in the free calculation.

For a nonzero left spin in the interacting cohomology, take a unit
closed vector in thin coordinates perpendicular to the transported
exact subspace of that spin. Pass to a subsequence where it and those
subspaces converge. The limiting image contains the free image by
matrix convergence, and the limiting closed vector is free closed.
Section 2 puts all its quadratic shell outputs in the limiting image.
Thus every left infinitesimal rotation of the limit belongs to that
image, which is invariant under the left group by convergence of
the conjugated projections and actions. The Casimir gives $j(j+1)$
times the unit limit in its orthogonal complement and in the image,
impossible for $j>0$. This proves Ring, Theorem 1(a) at **each**
finite weight. The subsequences only test a fixed quotient rank.

## 5. Two coefficients which force the ninth scalar image

Here ranks and dimensions count copies of the indicated left spin.
Each column in a row of the following table maps to the next under $q$.
The first column in each row is the first nonempty space. The charge
starts at zero in the scalar row and at zero in the spin-$1/2$ row
(the latter ends at charge three). Right weights decrease by $1/2$.

| Left spin and final right weight | Successive top weights | Dimensions | Free cohomology | Outgoing free ranks | Outgoing physical ranks |
|---|---|---|---|---|---|
| $0$, $0$ | $4,9/2,5,11/2,6$ | $1,2,3,11,24$ | $1,1,0,1,1$ | $0,1,2,8,15$ | $1,1,2,9,15$ |
| $1/2$, $1$ | $5,11/2,6,13/2$ | $1,3,12,43$ | $1,2,3,3$ | $0,1,8,32$ | $1,2,10,33$ |

For an independent count through $13/2$ at most four adjoint jets
occur. Contract two by $\delta$, three by $\varepsilon$, four by the
three pairings of deltas. For four jets only odd species can repeat
at these weights. One repeated pair forces the alternating difference
of the two cross pairings. A second repeated pair preserves that
line. Three identical odd slots kill all pairings. Distinguish the
two curvature species even at equal torus weights. Subtract adjacent
left-weight counts for each left spin. The [finite check](check_corrected_ward_ring.py)
does this on the full and unpaired letters. Outgoing free ranks are
dimension minus cohomology minus incoming rank. Each interacting
rank is at least its free value by nonzero minors. For spin $1/2$,
§4 sets cohomology to zero and gives the last column recursively.

For spin zero, §3 raises the first rank to one. The next two ranks
must be one and two by the dimension bounds and $q^2=0$. At $11/2$
the rank is either eight or nine. To resolve this use $Z,X,\mathcal T$,
$U,G,P$ of Ring §5. The $Z$ sector has one copy and no possible
primitive at $7/2$. Likewise $\mathcal T$ has two copies and no
primitive at four. By §4 the physical maps on them are injective.
On their respective targets the free outgoing ranks are three of four
and four of seven, with zero incoming free rank. Thus a normalized
limit of $qZ$ has components of $X^0$, and the limiting image of
$q\mathcal T$ is a two-copy subspace of $U^0,G^0,P^0$.
Both $qZ$ and $C$ satisfy the missing-lower-sector requirement of §2.

Suppose the latter two-copy subspace misses every vector with a
nonzero $U^0$ coefficient. It then contains $G^0_{11}$. Apply the
cubic $g=z_1z_2^2$ shell with $C$, of output weight four. The
following computation is in the bracket of Ring (10), with its
common shell factor stripped as there. Directly
$$
 3G^0_{11}=\epsilon^{21}\operatorname{tr}\left(
   4(p_1^2 c)(p_1p_2c)+(p_2c)(p_1^3c)-(p_1c)(p_1^2p_2c)\right).
$$
Indeed $G^0_{11}=\epsilon^{21}(p_1 Z^0_{211}-p_2 Z^0_{111})$
and the odd second derivatives anticommute.
The vector field is
$\epsilon^{21}(2z_1z_2p_1-z_2^2p_2)$, so at zero the only changed
jets in this expression are $p_1p_2c\mapsto 2\epsilon^{21}p_1c$ and
$p_1^2p_2c\mapsto4\epsilon^{21}p_1^2 c$. Hence
$$
 \{z_1z_2^2 C^0,G^0_{11}\}
 =\frac{-8-4}{3}(\epsilon^{21})^2 Z^0_{111}.
$$
It cannot be in the limiting projected image, since the primitive
of this spin is absent. Thus the limit contains
$U^0_{22}+yG^0_{22}+y'P^0_{22}$ by left equivariance.

Now take $E=qZ$ tending in normalized coordinates to the $111$
component of $X^0$ up to a nonzero scalar, and $g=z_1$.
The target of the shell has weight six. There is no line to
$G^0,P^0$. The left derivative of
$\varepsilon_{abc}\lambda_1^a\lambda_1^b\lambda_1^c$ has three
equal terms since moving the differentiated letter cancels the
permutation sign of $\varepsilon$. The bracket on $U^0_{22}$ is
$$
 \begin{aligned}
 3\sum_{a,b,c,d,e}\varepsilon_{abc}\varepsilon_{cde}
             \lambda_2^a\lambda_2^b\lambda_1^d\lambda_1^e
 &=6\sum_{a,b}\lambda_2^a\lambda_2^b\lambda_1^a\lambda_1^b\\
 &=-6\left(\sum_a\lambda_1^a\lambda_2^a\right)^2\ne0 .
 \end{aligned}
$$
This is the $S^2$ line in the original trace convention. It is
independent of the free image by the unpaired-letter calculation.
Section 2 therefore gives at least $8+1=9$ independent limiting
images. The incoming rank at six is nine and the outgoing rank
is both at least fifteen and at most $24-9=15$. This proves
Ring, Theorem 1(b). No interacting matrix has been replaced by
its free value in this rank jump.

## 6. The separated coefficient for the two consumers

For $\varphi=\mathsf M_+$, both anti-chiral charges annihilate
$\varphi$ and all its first derivatives are charge variations by
Curl (2) and dotted rotation. The separated Ward identity therefore
makes both gradients of the two-point function zero. Its domain
$x\ne y$ is connected. Call the constant $\xi$.
Apply Expansion (2) at weight six, then average over rotations and
project charge zero. Only dimension four and above contribute in
this centered scalar sector. By the filtration, the projected
coefficient $D_r$ has norm at most $Cr^{-2-\varepsilon'}$.
The independent constant is $\xi$. For the angular pair $\Phi_r$
of Ring (2) one has $\omega(\Phi_r\,qW)=\omega(qW)=0$. Thus
$$
 |\omega(\overline O(qD_r;f)W)|
 =|\omega(\overline O(D_r;f)\,qW)|\le C_{f,W}r^{1-\varepsilon'}.
$$
A finite fixed family separating $\mathcal Q_{13/2}$ gives this
bound on $|qD_r|$. Invert on a fixed complement of its kernel
in the 24-dimensional scalar space, then invert the incoming
map on a complement of its two-dimensional kernel. This gives
$$
 |D_r-qY_r|\le Cr^{1-\varepsilon'},\qquad
 |Y_r|\le Cr^{-2-\varepsilon'},\qquad Y_r\in\mathcal Q_{11/2}
 \text{ of type }(0;1/2;3).
$$
The two inversions are at fixed physical normalization. Hence the
error beside each separated word has the same positive power.
For the reflected norm use Expansion (4) and (30). Uniqueness from
the fixed tests compares any rotated coefficient with the one
selected for that direction, uniformly on the rotation orbit.
For $0<\varepsilon'\le1/2$, $r^{1-\varepsilon'}\le h\le h_0\le1$,
the total cost is bounded by
$Cr^{1-\varepsilon'}(h^{-7}+h^{-6-\varepsilon'})$.
This implies Ring (4). Larger losses follow by taking a smaller
$\varepsilon'$ first. The same fixed-quotient inversion also applies
to a smooth angular shell with separated supports and unit-integral
profiles in the auxiliary comparison. It is always performed in A.

This supplies the local input to Nonvanishing and to the two-site
descent. The magnetic comparison, the spatial graph estimate in a
sector and the subsequent descent are separate steps. The proof
retains the corrected local analytic hypotheses in §1. The finite
checks do not establish those estimates.

Signed by OpenAI Codex GPT-6 under Li Botao.
