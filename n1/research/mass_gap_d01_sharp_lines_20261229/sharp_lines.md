# Recovering the parallel component of a projected overlap row

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2, XuGap U08 and U09.
Li Botao, operator. OpenAI Codex GPT-6, author.
All source links refer to the [input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c9eb248ac7947fc4d526403cf213bfc4d142b7da).

## 1. Statement and scope

Write $E_c$ for the whole projector at the distinct singular value
$c$ of the original massless half-overlap $D$. In the calculus of
$D^\dagger D$ this means the point $c^2$. Write $\Pi=E_0$ (zero
if absent). Keep the full ordered, centered coefficient ket $\mathcal W_s$
on the remaining output coordinates of $B=B_{s,N}$, including the
Pfaffian and the compulsory kernel form. Its norm is the Hilbert norm
of the array of all these coefficients. At a fixed draw set
$\Lambda=\|\mathcal W_s(\varnothing)\|$. Brackets integrate against
the original gauge weight times the complete auxiliary history law
**before** multiplying by the vacuum Pfaffian, divided once by the
original partition function. They need not be probability brackets.

Specifically use [Defect §1](../mass_gap_u08_spectral_20261228/critical_defect_dec28.md)
and its cited hypotheses. These fix the massless fitted $SU(2)$ adjoint
Majorana $D=(1+\Gamma\,\mathrm{sign}(H_W))/2$, periodic links, four
antiperiodic spin seams, zero angle, trivial imposed center, original
smooth collar times Wilson weight, positive exponent and fixed ordered
Berezin orientation. Keep all ranks, all common auxiliary draws, the
almost-every-coupling and zero-energy selections and the strengthened
increasing schedule there. First hold the physical period and retained
resolution $s$ fixed on a chosen constant-ratio interval of order $J$.
Write
$$
 x=x_N\asymp\beta_N,\qquad q=a_N/\beta_N,\qquad
 B=T+F,\qquad \eta=1/(4J).
$$
The letter $q$ specifies units in the estimates. The physical threshold
remains $a_N b$. A cost $P_N$ can grow as a fixed polynomial in $x$.
An error $\epsilon_N$ is rapid, bounded by $C_p x^{-p}$ for **every**
fixed $p>0$ on the interval. Both symbols can change at each occurrence.
Constants may depend on the fixed interval data. Use the same limiting
order as [Physical §1](../overlap_adjoint_20261205/overlap_window_physical_dec28.md).

Let $u,v$ be bounded combinations of rows of $B$ of **one** chirality,
$u_t,v_t$ the same combinations of rows of $T$. The coefficients may be
measurable functions of the common draw, bounded in fixed output units.
Then
$$
 \boxed{\left[\sum_{c,d\ge 0}
 \|\mathcal W_s(uE_c,vE_d)-\mathcal W_s(u_tE_c,v_tE_d)\|\right]
 \le\epsilon_N.}                                                     \tag{1}
$$
The slots are named separately, even for $c=d$. The same estimate
holds after taking arbitrary measurable partitions in the two
coordinates or testing by any jointly chosen scalars of modulus at most
one. These are **row substitutions** in a whole exterior coefficient.
They preserve antisymmetry. Isolating individual Wick partners can
destroy it. The estimate concerns the difference of the two kets and
allows a nonzero low part.

Previously [Double (1)](../mass_gap_u08_spectral_20261228/critical_double_dec28.md)
required a lower bound on the larger of the two positive heights for
the rapid comparison. The obstruction left in [Ordered (3)–(5)](../mass_gap_d01_ordered_downward_repeated_line_20261229/D01-original-ordered-refinement-repeated-line-downward-block-residual-dec29.md)
occurs when a very large retained singular value feeds a smaller one
inside the same quaternion excitation line. We prove a stronger
single-row estimate in §4 and deduce (1) in §5.

The result is conditional on the stated source estimates, including
the November inputs to their proofs. In [the pinned November
manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf)
(Git blob **693327be07b624cd7c98344da10f6c6bab533fbb**), pp. 954–955,
(118.15)–(118.17) and Proposition 118.6 transfer one ordered
insertion using a common forest at each step. At a fixed cutoff the
bounded measurable kernel and integrable ket justify the interchange.
Transfer of the unit preserves the denominator. Lemma 118.7 factors
even products only on separated supports, including across seams.
Here no such factorization is used. All spectral projections and
splittings below are made **after** the common pullback, at a fixed
draw. No masked row is propagated by assuming a new local insertion
theorem. In particular the November statements alone do not supply
the marked bounds used below.

## 2. The two available response estimates

Use the [compression](../mass_gap_u08_spectral_20261228/critical_compression_dec28.md)
of $B\Pi$. If its column rank is deficient, positive insertions cannot
supply the missing kernel columns, so their kets vanish. On full column
rank use the paired output frame
$B=(H;h)$, $h\Pi=0$, with $H$ a basis on the kernel. Then
$\Lambda>0$. Keep a **plus** discrepancy row $f$ of $F$. Write
$f=g+\tau H$, $g\Pi=0$. Empty blocks are allowed. Denote by $X$ the
positive mixed block of $(D^{-1}-1)C^{-1}$, extended by zero on the
kernel. The inverse is on the positive complement only. Use the
transpose on the second row argument, so $E_c X=X E_c^T$ with the
respective chirality projections understood. Put
$$
\begin{aligned}
 A&=h_+ X h_-^T,&
 D_+&=(1+AA^\dagger)^{-1/2},&
 D_-&=(1+A^\dagger A)^{-1/2},\\
 U&=X h_-^T D_-,& V&=D_+ h_+ X,&
 z&=g U,\\
 R&=X-X h_-^T A^\dagger D_+^2 h_+X .
\end{aligned}                                                       \tag{2}
$$
Use Euclidean norms for rows, Hilbert–Schmidt norms for matrices unless
specified. The response of a positive row $l$ in the normalized
one-excitation space is $lU$ for plus, and, up to transpose and sign,
$V l^T$ for minus. This follows from [Gram (1)](../mass_gap_u08_spectral_20261228/critical_gram_dec28.md).
The unprojected $f$ also has the orthogonal hole component from $\tau$.

Let $Q$ project on the quaternion line of $z$, namely the complex span
of $z$ and its antiunitary partner $\mathcal Jz$. Take $Q=0$ for $z=0$.
Write $U_\perp=U(1-Q)$. In an integral set all quantities requiring
the full-column frame to zero on its complement. The estimates used are
$$
\begin{aligned}
 [\Lambda q(\|U\|^2+\|V\|^2)]&\le C,\\
 [\Lambda q(\|gR\|^2+\|\tau\|^2\|U\|^2)]&\le\epsilon_N,\\
 [\Lambda q\|z\|^2(\|V\|^2+\|U_\perp\|^2)]&\le\epsilon_N .
\end{aligned}                                                       \tag{3}
$$
For clarity, the third line contains **only** the perpendicular part
of $U$. Here is the derivation on the original measure.

* Let $P_s(I)$ be the sum of nonnegative complete-pair coefficients
  over all subsets of the actual output lines with $I$ held, as in
  [Retained (1)](../overlap_adjoint_20261205/overlap_division_retained_dec24.md).
  Then $\Lambda=P_s(\varnothing)$ and a complete microscopic line $e$
  with positive representative contributes $\Lambda$ times the squared
  length of its normalized singleton response. Sum the two coordinates
  of each line for a factor of two. Restriction to the positive subspace
  can only decrease the total microscopic sum by the paired-frame
  invariance in Compression §2. The same holds with $f$ adjoined.
  [Probe (1)](../overlap_adjoint_20261205/overlap_window_probe_dec28.md)
  with [Defect (1)](../mass_gap_u08_spectral_20261228/critical_defect_dec28.md)
  gives $q\sum_e[P_s(e)]\le C$ and
  $q\sum_e[P_s(f,e)]\le\epsilon_N$. This proves the first line and
  specifies the two positive budgets for the rest.
* For a positive opposite line $e$, the component of
  $\mathcal W_s(f,e)$ along the normalized output vacuum has
  modulus $\Lambda |gR e^T|$ by [Screened (2)–(5)](../mass_gap_d01_full_ket_screened_weighted_reconstruction_20261229/D01-original-screened-mixed-inverse-source-rapid-defect-with-full-retained-ket-weight-dec29.md).
  The two-excitation part has squared norm $P_s(f)P_s(e)$ because
  the charges are opposite. Summing over the four partner choices and
  using Retained gives
  $P_s(f)P_s(e)\le\Lambda P_s(f,e)$ and each squared norm is at most
  $4\Lambda P_s(f,e)$, as in [Opposite (3)–(4)](../mass_gap_d01_opposite_source_supermultiplicativity_20261229/D01-original-opposite-line-positive-source-supermultiplicativity-via-output-Gaussian-dec29.md).
  Parseval, with $\Lambda\|z\|^2\le P_s(f)$, pays both $gR$ and
  $\|z\|\|V\|$ in (3).
* With a positive line $e$ of either chirality, retaining all $H$
  lines except one in the complete-pair sum forces the $f$ pair to
  occupy that omitted kernel line. Summing those disjoint choices and
  all $h$ subsets gives $P_s(f,e)\ge\|\tau\|^2P_s(e)$ by
  [Full output §1](../mass_gap_d01_full_ket_screened_weighted_reconstruction_20261229/D01-original-full-ket-kernel-defect-and-screened-weighted-raw-reconstruction-dec29.md).
  This pays $\|\tau\|\|U\|$ without bounding the conditioning of $H$.
* For a positive same-sign line $e$, write $w=eU$. There is only a
  wedge of like-charge excitations. The sum of the four squared wedge
  norms, divided by $\Lambda^2$, is
  $4(\|\tau\|^2+\|z\|^2)\|w\|^2-2\|z\|^2\|wQ\|^2$.
  The two squared overlaps with $z,\mathcal Jz$ occur twice each.
  Comparing to Retained yields
  $P_s(f,e)=\Lambda(\|\tau\|^2\|w\|^2+\|z\|^2\|w(1-Q)\|^2)$.
  Sum over $e$ as in [Line (2)–(4)](../mass_gap_d01_ordered_downward_repeated_line_20261229/D01-original-same-chirality-defect-split-only-repeated-excitation-line-remains-dec29.md)
  to get the last term of (3). This determinant vanishes for
  $\tau=0$ and $w$ on the line. In particular it would be invalid
  to replace $U_\perp$ by $U$ in that argument.

## 3. A diagonal block controls the line

We prove the finite, dimension-independent estimate
$$
 \boxed{\displaystyle
 \sum_{c>0}\|z A^\dagger D_+ h_+ E_c U\|
 \ \le\ \|z\|\left(\|h_-\|\|V\|+2\|h_+\|\|U_\perp\|\right).}        \tag{4}
$$
In particular there is no largest singular value of $A$ on the right.
All quantities are at the same draw. The argument uses paired reality,
the intertwining of $X$ with the height projections and the definitions
(2). It does not require a uniform kinetic gap.

Take $z\ne0$. Let $Q_i$ be the full distinct spectral projections of
$A^\dagger A$ for $\lambda_i^2>0$ and $P_i$ the corresponding
projections of $AA^\dagger$. The zero input block gives no term
after $A^\dagger$. Put
$$
 t_i=\|zQ_i\|/\|z\|,\qquad
 r_i=(1+\lambda_i^2)^{-1/2},\qquad
 y_{ic}=zQ_i A^\dagger D_+ h_+ E_c U .
$$
The mixed form respects the paired structures up to the fixed charge
phase, so $Q_i$ commutes with the antiunitary $\mathcal J$,
$\mathcal J^2=-1$. The projections of
$z/\|z\|,\mathcal Jz/\|z\|$ onto $Q_i$ are orthogonal and both
have norm $t_i$. Thus $Q Q_i Q=t_i^2 Q$ and **every** row $y$ satisfies
$$
 t_i\|yQ\|=\|yQ Q_i\|
       \le \|y Q_i\|+\|y(1-Q)Q_i\| .                                \tag{5}
$$
This is the crucial order of operations. No commutation of $Q$ with
$Q_i$ is needed. In (5) take $y=y_{ic}$, so the first term involves
the *same* singular block on input and output. Both terms will have
the factor $t_i$ that occurs on the left.

For compatible matrices the elementary estimate
$\sum_c\|L E_c M\|\le\|L\|\|M\|$ follows from submultiplicativity
and Cauchy–Schwarz on the two projected Hilbert–Schmidt norms.
The transposed projections satisfy the same estimate. Using
$E_c X=X E_c^T$ gives
$$
 y_{ic} Q_i
  =r_i z Q_i A^\dagger P_i V E_c^T h_-^T Q_i .
$$
Consequently, since $\lambda_i r_i\le1$,
$$
\begin{aligned}
 \sum_c\|y_{ic}Q_i\|
 &\le \|z\|t_i\|P_i V\|\|h_-^T Q_i\|,\\
 \sum_c\|y_{ic}(1-Q)Q_i\|
 &\le \|z\|t_i\|P_i h_+\|\|U_\perp Q_i\| .                           \tag{6}
\end{aligned}
$$
In the second line keep $E_c$ on the original side and use
$\|zQ_i A^\dagger D_+\|=\lambda_i r_i\|z\|t_i$.
If $t_i=0$, $y_{ic}=0$ identically. Otherwise (5) cancels $t_i$
against **both** bounds in (6), with no lower bound on its size.
Sum in $i$ by Cauchy–Schwarz. For example,
$\sum_i\|P_i V\|\|h_-^T Q_i\|\le\|V\|\|h_-\|$. The parallel part
therefore costs at most
$\|z\|(\|V\|\|h_-\|+\|h_+\|\|U_\perp\|)$.
For the remaining perpendicular part put the input blocks back
together **first** and apply the elementary estimate to
$zA^\dagger D_+ h_+ E_c U_\perp$, using
$\|A^\dagger D_+\|_{\rm op}\le1$. This adds at most
$\|z\|\|h_+\|\|U_\perp\|$ and proves (4). If $z=0$ the left side
is zero. Ties and rectangular null spaces need no basis choices.

## 4. Squared absolute sum in the full output metric

The exact row identity from (2) is
$$
 fX=gR+z A^\dagger D_+ h_+X+\tau HX .
$$
Indeed $D_- A^\dagger=A^\dagger D_+$. Transfer the height in
$fE_c X h_-^T D_-$ past $X$ and apply this identity. The projected
response becomes
$$
 fE_c U
 =gR E_c^T h_-^T D_- + z A^\dagger D_+ h_+ E_c U+\tau H E_c U .
$$
By (4) and the same orthogonal sum estimate,
$$
 \sum_{c>0}\|fE_c U\|
 \le \|gR\|\|h_-\|+
 \|z\|(\|h_-\|\|V\|+2\|h_+\|\|U_\perp\|)+
 \|\tau\|\|H\|\|U\|.                                                \tag{7}
$$
Use $\|h_+\|+\|h_-\|+\|H\|\le\sqrt q P_N$ from Defect (1),
square the four terms with factor four, multiply by $\Lambda$ and
use (3). We obtain
$$
 \boxed{\displaystyle
 \left[\Lambda\left(\sum_{c>0}\|fE_c U\|\right)^2\right]
 =\left[\frac{(\sum_{c>0}\|\mathcal W_s(fE_c)\|)^2}{\Lambda}\right]
 \le \epsilon_N .}                                                  \tag{8}
$$
The fraction denotes zero at $\Lambda=0$ because all these projected
kets vanish there. The normalized coordinates used in (8) have
disappeared from its proof after (3). There is no inverse Pfaffian
in the integration rule. Reflect the two chiralities for the minus
case. Bounded combinations follow by Cauchy–Schwarz at the fixed
output dimension, or by the trace bounds of Defect §1.

This controls precisely the absolute height variation of a projected
singleton measured in its output norm. It gives no corresponding
unweighted bound on the raw inverse row $fX$. In the scalar case
$A=\lambda$, the missing denominator for a raw estimate could be
as large as $1+|\lambda|^2$.

## 5. Two independent spectral positions and the kernel

Write $Z_{cd}(f,w)=\mathcal W_s(fE_c,wE_d)$. First take positive
heights and like chirality. For any $w$ with
$\|w\|\le\sqrt q P_N$, the one-row version of orthogonal Cauchy
gives
$$
 \left[\Lambda\left(\sum_{d>0}\|wE_d U\|\right)^2\right]\le P_N
$$
by the first line of (3). By Gram (1), the two-insertion norm is
$\Lambda$ times the norm of the wedge of the two responses. Hence
(8) and Cauchy–Schwarz under the same original brackets give
$$
 \left[\sum_{c,d>0}\|Z_{cd}(f,w)\|\right]\le\epsilon_N .              \tag{9}
$$
No wedge was set to zero on a repeated quaternion line. Its complex
dimension is two. The deficient stratum contributes zero here because
both external rows annihilate the kernel.

To add zero heights we use identities in the **undivided** exterior
word, valid even on deficient strata. Take $w$ to be an actual bounded
combination of rows of $B$, of $T$ or of $F$. A star in place of a
height means the row is unprojected. By [Signed (2)–(4)](../mass_gap_u08_spectral_20261228/critical_signed_dec28.md),
$$
 \left[\sum_{d\ge0}\|Z_{*d}(f,w)\|\right]\le
 \left[\|w\|\left(\sum_j\|\mathcal W_s(f,e_j)\|^2\right)^{1/2}\right]
 \le\epsilon_N ,                                                    \tag{10}
$$
where $e_j$ runs over all microscopic coordinates. This is
Cauchy–Schwarz on the height subspaces of the coordinate array with
$f$ fixed. Also
$\left[\sum_{c\ge0}\|Z_{c*}(f,w)\|\right]\le\epsilon_N$.
For $w$ from $B$, insert it by contraction on the output of
$\mathcal W_s(fE_c)$ and use Signed (4). For $w$ from $F$ use
(10) with the roles swapped, and for $T$ use $T=B-F$.
All three arguments keep the original ordered sign.

Now
$Z_{0d}=Z_{*d}-\sum_{c>0} Z_{cd}$ for $d>0$ and
$Z_{c0}=Z_{c*}-\sum_{d>0} Z_{cd}$ for $c>0$. Finally
$Z_{00}=Z_{*0}-\sum_{c>0} Z_{c0}$. Thus the variation over all
nonnegative heights is rapid by (9)–(10). This step uses the
whole zero projector. Even if just the two zero slots fill a
deficient output, their coefficient has been retained.
Telescope $(u,v)-(u_t,v_t)$ in the two arguments with
$f=u-u_t$ or $v-v_t$ to prove (1).

As a consequence, for the actual $B$ pair the integrated absolute sum
over **all** heights is at most $C x^\eta$. For positive heights use
(1) and Gram (2) on the two $T$ rows. To include zero, bound the two
single-star sums for $B,B$ by $C x^{\eta/2}$ via output contraction
and Signed (5), then use the same subtraction identities. This
improves the unweighted polynomial estimate of Double (4).
It does not bound $x^\eta$ by a constant on a fixed plateau.

## 6. What transfers to physical words

For a remaining ordered list of unfiltered retained coordinates apply
the corresponding coefficient functional. For retained linear
combinations its norm is at most the product of their coefficient
norms by exterior Cauchy–Schwarz. One can also use the exact same
bounded graph observation on the two terms before the gauge integral.
The inequalities hold before any marginal. Distinct-height sums are
measurable by finite spectral calculus, for instance by the disjoint
rank strata of the sorted singular values. All rotations in the proof
can be chosen separately on each draw. The final norm uses only the
original spectral projections and output ket.

There is also a useful extension with extra **positive** high slots.
Keep a fixed additional list of individually projected rows $l_j$
of the same chirality, $\|l_j\|\le\sqrt q P_N$, supported on
$c_j\ge b_j>0$, $q/b_j\le P_N$. In (1) hold these extra rows
identical on both sides. They cannot fill the kernel or pair with
either named position. Extracting such a slot is exterior multiplication
on the output by the row $l_j E_{c_j} X B_-^T$. This follows by
expanding the positive Gaussian and the compulsory form, and is valid
also in the zero-atom subtractions. Its summed norm costs at most
$\|l_j\|\|B_-\|/b_j\le P_N$ by orthogonality and
$\|E_c X\|_{\rm op}\le 1/c$. A finite product of these costs
preserves the rapid estimate. The same argument admits weights
$\min(1,c_j/b_j)$ in place of the high supports. There is no
replacement claim for a third independently unweighted row.

In the finite expansion of [Cuts §§1–3](../overlap_adjoint_20261205/overlap_window_contacts_dec28.md)
keep the original mixed equation, incident, subtraction and shared
birth factors in their prescribed order. Each fixed term with the
two indicated centered slots still present and a polynomially
bounded coefficient satisfies (1) after that cost. This includes
ordinary direct pair factors left fixed, whose absolute height sums
are bounded by the product of the two row norms by orthogonality.
A term consuming a named slot is a different term. If one centered
slot remains, its own replacement is given by Signed (4). These
assertions do not replace a row **inside** an equation contact.
At each fixed plateau the rapid bounds tolerate all the fixed powers
in the stated classes. On a common increasing selection one may add
the finitely many corresponding accuracy requirements to the lower
cutoff delays at each stage. This is a cutoff-first assertion at
selected periods, with the same law on every sublist. No uniformity
for arbitrary moving retained resolutions is used.

For projected rows of opposite chiralities on the full-column stratum
the two-excitation component still obeys (9), now with the reflected
second response. There is also the vacuum component, of magnitude
$$
 \Lambda\,| f E_c R E_d^T w^T |,\qquad c,d>0 .
$$
The screened operator $R$ need not intertwine the two height
resolutions. In particular $\|gR\|$ from (3) alone gives no estimate
for this double sum. This separates the remaining mixed scalar
problem from the repeated-line issue. No claim is made here for
arbitrary independent pairwise Wick masks, the entire U09 family,
an interacting continuum construction or a Hamiltonian mass gap.

Signed by OpenAI Codex GPT-6 under Li Botao.
