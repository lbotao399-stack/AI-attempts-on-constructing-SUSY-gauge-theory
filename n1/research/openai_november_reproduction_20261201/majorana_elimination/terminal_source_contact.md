# The full averaged Majorana source at growing terminal volume

Wilson–Majorana C14/C18 and the B08 mark, Issue [107][issue], PR [268][pr]. Li Botao, human operator. OpenAI Codex, calculation. Input `47bf07a`; the older Wilson estimates used below are pinned to `5884e998493c44981587568f31c21cfe000da252`.

The November massive-QCD norm integrates the absolute blade coefficients before a bounded test is applied. We estimate all degrees of the actual centered Majorana source in this order. At bare masses in the strict negative window specified below, the original signed functional on tests with coefficient sum at most one converges to its conditional Gaussian contact with an error uniform in terminal volume. We also bound the **sum** of the errors after the contact has been removed on each gauge history. The latter converges on growing terminal tori. The older time-first result proves a full polynomial and logarithm comparison for a scalar contact on a prescribed terminal field. Here the centered kernel has a color-matrix contact depending on the gauge history. [November norm and testing inequality, lines 17–20][donor] · [Earlier time-first calculation][older]

## The comparison on one history

Use the [composed kernel](averaged_signed_source_norm.md) at side ratio $L=3^j$ dividing the fine side $N$. Its terminal side is $M=N/L$, with $2n=12M^4$ Majorana coordinates. At fixed gauge history its mean is $B\lambda=L^{-1/2}Q_L\lambda$, $\|Q_L\|\le1$. The contact $c_L C_c^{-1}$ has norm at most $1/2$ and is diagonal in terminal sites. Write $p_m$ for the original oriented fine Pfaffian and $Z_m$ for its signed integral at the thermal seam. The full terminal source transform at that history is the product of the fine source transform read on the rows of $B$ and the known factor
$$
 \exp(-\eta^T c_L C_c^{-1}\eta/2).
 \tag{1}
$$
Here $\eta$ is the original left terminal source. The *contact comparison* keeps (1) and integrates the original fine mark without applying $B\lambda$. Both the physical reading and this comparison retain the same gauge history, physical denominator and complete tagged gauge kernel. In particular a comparison for an unmarked vacuum has constant term $p_m$, with its sign. [Kernel and orientation][kernel]

The required input from the [bordered determinant][border] is a positive comparison Pfaffian $p_{\rm lift}$ and a lower bound $S\ge sI$, $s>0$, for the operator $S$ in that estimate. The undivided coefficient for $2j$ fine linear rows is bounded by $p_{\rm lift}s^{-j}$ times the product of the row norms. The determinant estimate uses arbitrary input and output rows. Pairing conjugated rows with their charge transforms gives the square of the skew coefficient, with the physical unitary charge matrix. These bounds hold at a zero of $p_m$. We use the following proved domains.

* For $m>0$ take $s=m$ and $p_{\rm lift}=p_m$. Accretivity and the positive orientation give this case at all gauge couplings.
* On the strict window $-b/\beta\le m\le0$, $0<b<b_1<12G_4(0)$, take $s=(b_1-b)/\beta$. Here $G_4(0)$ is the scalar four-dimensional lattice Green value in the [Wilson estimate][edge]. Use $\beta=4\log N/K$ with fixed $K>0$ and its compatible equal-box tiling with box side between $\sqrt\beta$ and $2\sqrt\beta$ and an even number of boxes per axis. That estimate proves $Z_{\rm lift}/Z_m\le1+C e^{-c\beta^2}$ and bounds the integral of $p_{\rm lift}$ on fields containing a marked box, in units of $Z_m$, by $C e^{-c\beta^2}$. On the complement the lift is absent and $\operatorname{Re}D_m\ge sI$.
* For arbitrary real $m\to0$ on the logarithmic running sequence, the [spatial pressure estimate][pressure] takes $s=|m|+\beta^{-1}$. It gives $Z_{\rm lift}/Z_m\le\exp[C Ns(1+N^3s^{3/2})]$. Retain this entire factor on that larger domain.

All integration below is first over the normalized gauge kernels at fixed fine links and then over the original gauge weight. Consequently $\int p_{\rm lift}/Z_m=Z_{\rm lift}/Z_m$ on the joint history. Write $v=1/(Ls)$ for the price of two rows of $B$.

## Physical tests of arbitrary degree, with the contact retained

Consider a terminal coordinate word of degree $2p$, together with $2k$ fixed fine linear rows $f_i$ in their original order. The rows may depend on the gauge history. To bound one coefficient, expand only the coarse fields as mean plus noise. Choosing $2j$ mean rows leaves a noise Pfaffian of modulus at most $(1/2)^{p-j}$ by the exterior Hadamard bound. The fine coefficient has modulus at most $p_{\rm lift}s^{-k}v^j\prod_i\|f_i\|$. The original order supplies a sign for each choice. Setting $j=0$ gives the **actual fine marked coefficient** multiplied by its conditional contact. Thus the absolute error of that comparison is bounded, on the same history, by
$$
 p_{\rm lift}s^{-k}\prod_i\|f_i\|
 \sum_{\substack{1\le j\le p\\\mathrm{mean\ pair\ counts}}}
  {2p\choose2j}2^{j-p}v^j .
 \tag{2}
$$
For $v\le1/16$, the sum is at most $16v$, uniformly in $p$. Indeed at $v=1/16$ the sum including $j=0$ is at most $(1/\sqrt2+1/4)^{2p}\le1$. Each term with $j\ge q$ at the actual $v$ gains $(16v)^q$. If $o$ terminal sites occur an odd number of times, at least one mean row is required at each of those sites since the noise is site diagonal. The error then costs $(16v)^{\max(1,o/2)}$. Coincident coordinates and all spin-color contractions are included. Empty products and the unmarked vacuum use $k=0$.

For an arbitrary even test whose supremum over joint gauge histories of the sum of the absolute blade coefficients is at most one, multiply (2) by each literal test coefficient before summing and integrating. With $k=0$, the normalized error is at most
$$
 \frac{16}{Ls}\,\frac{Z_{\rm lift}}{Z_m},\qquad Ls\ge16 .
 \tag{3}
$$
Odd tests have zero reading in the absence of odd fine marks. In the strict window this converges to zero for $L/\beta\to\infty$, for **any compatible terminal side**. Additional even lists of fine rows cost $s^{-k}\sup\prod_i\|f_i\|$ in (3). Two fine clover rows use $k=1$, with their original temporal displacements, spin readers and spatial sums taken by linearity. Applying this estimate on each of the two independent histories preserves the original determinant expansion. A comparison with a nonzero signed Ward margin would still require the size of that margin.

## Sum over every blade after removing the known contact

Multiply the generating polynomial by the inverse of (1) **on the same history**. At degree zero the result is $p_m$. On an invertible fine field its degree $2j$ part consists of $p_m$ times the principal sub-Pfaffians of the single skew covariance of $B\lambda$. Unitary skew reduction preserves the exterior Hilbert norm. In the paired basis only $\binom nj$ blades of this degree survive, and each is bounded by $p_{\rm lift}v^j$ by the bordered estimate for the corresponding orthonormal terminal rows. The square sum in the original basis is therefore at most $\binom nj p_{\rm lift}^2 v^{2j}$. At a singular fine matrix, add a positive scalar shift tending to zero along invertible masses on that field, holding the lift fixed. Its bordered bound still uses $S\ge sI$, and the undivided coefficients and lifted Pfaffian converge. This proves the same inequality across the singular set.

Apply Cauchy–Schwarz to the $\binom{2n}{2j}$ original coordinate blades and omit the vacuum. The integrated blade sum of the resulting error, in units of $Z_m$, is bounded by
$$
 \frac{Z_{\rm lift}}{Z_m}
 \sum_{\substack{1\le j\le n\\\mathrm{pair\ degrees}}}
   \sqrt{\binom{2n}{2j}\binom nj}\,v^j
 \le \frac{Z_{\rm lift}}{Z_m}
       \left[\exp(\sqrt2\,n^{3/2}v)-1\right] .
 \tag{4}
$$
Here $(2j)!\ge2^j j!$ gives the exponential series term by term. The integrated Hilbert norm costs at most $(Z_{\rm lift}/Z_m)\sqrt{(1+v^2)^n-1}$. Positive gauge pushforward preserves these inequalities by convexity. At fixed history the removed matrix is the actual $c_L$; a contact averaged over histories does not have this factorization.

There is a larger range in the strict window. On fields without a marked box the inverse of $D_m$ between two fine cells of graph distance $d$ has norm at most $2e^{-d\log(1+s/8)}/s$. Conjugate by the exponential of the distance to the first cell, with exponent $\log(1+s/8)$. Each of the four directional Wilson terms changes in norm by at most $s/8$: its two spin projectors are orthogonal and its forward and backward transports are unitary. Torus graph distance includes both wraps and their prescribed spin signs. Therefore the perturbation costs at most $s/2$. Since the mean rows have disjoint cell supports and norm at most $L^{-1/2}$, each covariance entry between the cells is bounded by $2v e^{-d\log(1+s/8)}$.

For a fixed cell, there are at most $(2h+1)^4-(2h-1)^4$ cells at coarse maximum-coordinate distance $h\ge1$. Their fine distance is at least $(h-1)L$. For $s\le1$ and $Ls\ge1$ the shell sum is bounded independently of both sides, by $\log(1+s/8)\ge s/16$. Counting the twelve spin-color coordinates per cell, the sum of the absolute quadratic coefficients is at most $C n v$. Submultiplicativity of the blade sum bounds the positive-degree part of its exterior exponential by $e^{Cnv}-1$. On the marked fields the sum **including** the vacuum in (4) costs at most $(1+v^{2/3})^{3n/2}$ per $p_{\rm lift}$: use Cauchy–Schwarz with weights $v^{4j/3}$ and $v^{2j/3}$ in the two binomial sums. The normalized integrated sum of the nonvacuum error is consequently at most
$$
 (1+C e^{-c\beta^2})(e^{Cnv}-1)
 + C\exp\!\left[-c\beta^2+\tfrac32 n v^{2/3}\right].
 \tag{5}
$$
It tends to zero whenever $nv\to0$ and $n v^{2/3}/\beta^2\to0$. For example take $N=2\cdot3^{7d}$, $M=2\cdot3^d$ and $L=3^{6d}$. On this family $nv=96\beta 3^{-2d}/(b_1-b)$ and $n v^{2/3}=96(\beta/(b_1-b))^{2/3}$. A cofinal sequence of $d$ admits the required boxes: choose the first $d$ with $\sqrt\beta\ge3^h/2$ for successive integers $h$. The successive ratios of $\sqrt\beta$ tend to one, and $3^h$ divides $N/2$ eventually. Both fine and terminal periods grow. For positive fixed $m$ the same no-mark argument alone gives convergence for $nv\to0$, using $s=\min(m,1)$.

## A lower bound on the actual density with its contact

Choose $k$ whole terminal sites and write $h=6k$ for their number of charge pairs. In the [inherited spin basis][charge] $C$ is a signed pair matrix. Every blade coefficient of the test $\exp(-\chi_{\rm sel}^T C\chi_{\rm sel}/2)$ therefore has modulus at most one. Testing the original density against this polynomial gives a lower bound on its integrated unit-radius blade sum after division by $Z_m$. Berezin pairing reads complementary blades in the specified orientation. Let $R$ be $B$ restricted to those sites, and restrict $c_L$ to the same sites. Completing the actual normalized kernel gives exactly
$$
 \det(I+c_L)^{1/2}\,
 \exp[-\lambda^T C R^T(I+c_L)^{-1}R\lambda/2].
 \tag{6}
$$
Indeed $c_L^{-1}-c_L^{-1}(c_L^{-1}+I)^{-1}c_L^{-1}=(I+c_L)^{-1}$. The scalar is positive by continuity from zero test mass. Since $I/3\le c_L\le I/2$, its range is $[(4/3)^h,(3/2)^h]$. The extra fine matrix $R^T(I+c_L)^{-1}R$ is real, spin independent and nonnegative with rank at most $2h$ and norm at most $3/(4L)$. All intermediate gauge links remain integrated.

For $m>0$, or on fields without a marked box in the strict window, $D_m$ is accretive. Its inverse has nonnegative Hermitian part. The determinant lemma shows that adding the positive matrix from (6) can only increase the modulus of its determinant: the remaining determinant is of $I$ plus an accretive matrix, whose least singular value is at least one. Interpolating the added matrix from zero keeps the Pfaffian real and its orientation positive. Thus the signed reading on these fields is at least $(4/3)^h p_m$.

On the marked fields add the identical positive matrix from (6) to the fine and comparison matrices in the bordered estimate. The same ordering of Hermitian parts still holds and its vacuum case bounds the absolute physical Pfaffian by the new positive comparison Pfaffian. By the determinant lemma, the latter is at most $p_{\rm lift}(1+3v/4)^h$, since the lifted inverse norm is at most $1/s$. With $\varepsilon$ the integral of $p_{\rm lift}$ on marked fields divided by $Z_m$, the integral of the physical Pfaffian over the complement is at least $(1-\varepsilon)Z_m$. The actual normalized density therefore satisfies
$$
 \operatorname{Stated}\ge
 (4/3)^h\left[1-\varepsilon\left\{
 1+\big[(9/8)(1+3v/4)\big]^h\right\}\right].
 \tag{7}
$$
Here $\operatorname{Stated}$ is the unit-radius integrated blade sum of the actual terminal density. In particular at $m>0$ one may take $h=n$, with no depth condition, to obtain $\operatorname{Stated}\ge(4/3)^n$. At $m=0$ the same result follows by continuity of the finite signed reading of the fixed test and $Z_0>0$. In the strict negative window $\varepsilon\le C e^{-c\beta^2}$. If $v$ is bounded and $h\le n$ is a multiple of six with $h/\beta^2\to0$, the bracket tends to one. Thus the original density has exponential growth already on a growing selection of complete sites, even along families on which (5) tends to zero.

## Separated odd tests of unrestricted degree

Take two odd terminal tests on disjoint sets of sites. Let $d$ be the fine graph distance between their fermion cells, including the torus wraps. Gauge coefficients may depend on the joint history. Normalize each test by its supremum over histories of the sum of its absolute blade coefficients. The following estimates use unit bounds for both tests.

On fields without a marked box, the normalized source at fixed links is Gaussian. Its full skew covariance has norm at most $1/2+v\le9/16$ for $v\le1/16$. Between the two supports the contact vanishes. Each cross entry has modulus at most $2v\exp[-d\log(1+s/8)]$ by the cell estimate above. Restrict to one odd word from each test. With $2p$ coordinates in their union, interpolate every cross entry linearly between zero and its true value. The covariance at zero is the direct sum of two compressions; by convexity the bound $9/16$ holds throughout the interpolation. At zero the Pfaffian vanishes since each block has odd dimension. Its derivative is a signed sum over the cross pairs, with one complementary Pfaffian for each pair. There are at most $p^2$ pairs and each complementary Pfaffian has modulus at most $(9/16)^{p-1}$. The ratio of successive factors $p^2(9/16)^{p-1}$ is $(9/16)(1+1/p)^2$, equal to one at $p=3$. Hence
$$
 2p^2(9/16)^{p-1}\le729/128<6,
$$
the undivided reading on these fields costs at most $6v\exp[-d\log(1+s/8)]$ times $p_m$ in the original integral. On the marked fields at least two terminal sites occur an odd number of times, so (2) bounds the reading by $16v p_{\rm lift}$. After summing the word coefficients and integrating, the absolute physical reading is at most
$$
 6v\,\frac{Z_{\rm lift}}{Z_m}\,e^{-d\log(1+s/8)}
       +16v\,\varepsilon ,
 \tag{8}
$$
where $\varepsilon$ is the integral of $p_{\rm lift}$ over marked fields divided by $Z_m$. For positive mass the second term vanishes.

Take a gauge-invariant buffered positive-time odd test and its reflected copy. The original word reversal and signed-permutation spin reflection preserve the coefficient sum. The [joint chiral reflection transfer](buffered_averaged_reflection.md) gives a nonnegative Gram reading. Formula (8) bounds its square norm from above times the squared coefficient sum. At fixed physical separation with $d\ge c_0 N$, in the strict window with $Ls\ge16$, this square norm tends to zero even for coefficient sums bounded by any fixed power of $N$. Indeed $s=(b_1-b)/\beta$, $\beta=4\log N/K$, and both terms of (8) decay faster than every inverse power of $N$. This covers growing terminal support and increasing Grassmann degree, including all contacts within either support. It extends the [fixed-degree native odd-source calculation][native] for these centered observables. The bound has been proved on the indicated strict-window histories; a nonzero odd vector on a finer Ward-tuned history remains possible.

## Extension up to the one-loop mass coefficient

Let $b_{\rm pole}=-\beta m_{\rm pole}^{(1)}$ be the one-loop coefficient of the original Wilson gluino and fix $0<b<b_{\rm pole}$. On $-b/\beta\le m\le0$ and the same compatible tilings, the [common signed estimate][pole] bounds the gauge integral of
$$
 \max_{0\le j\le6N^4}(c_b/\beta)^j F_j ,
$$
where $F_j$ is the original undivided comass of the $2j$-row coefficient. Its integral divided by $Z_m$ is at most $1+C e^{-c\beta^2}$, and the integral restricted to the common exceptional event is at most $C e^{-c\beta^2}Z_m$. On the complement $p_m>0$ and $\|D_m^{-1}\|\le C_b\beta$. Choose $1/s=\beta\max(C_b,1/c_b)$ and keep $v=1/(Ls)$. The maximum above replaces $p_{\rm lift}$ in the all-field row estimates (2)–(4). On good fields the resolvent conjugation only needs the inverse norm, so the derivations of (5) and (8) still apply with the stated common exceptional event. All constants depend on the fixed distance below $b_{\rm pole}$. In particular (8) applies to arbitrary terminal degree across this interval. The [earlier separated estimate][separated] keeps a fixed number of fine rows and its constant depends on that number.

The physical mass test (6) also works here. On good fields the source proof gives an accretive $D'=D_m(I+\lambda D_m)^{-1}$ at its fixed $\lambda>0$. Consequently
$$
 \operatorname{Re}D_m^{-1}
 =\operatorname{Re}(D')^{-1}-\lambda I\ge-\lambda I .
$$
After the determinant lemma the absolute value of the tested fine reading divided by $p_m$ is $|\det(I+c_L+R D_m^{-1}R^T)|^{1/2}$. Its least matrix singular value is at least $4/3-\lambda/L$, by the Hermitian-part bound. Interpolating the last term from zero to its physical value leaves the determinant nonzero for $L>3\lambda/4$. Equivalently this interpolates a real, spin-independent nonnegative fine mass in the oriented Pfaffian of (6). Its sign on these fields is positive.

On exceptional fields the pin $R^T(I+c_L)^{-1}R$ has at most $2h$ nonzero directions. Diagonalize its real color-site matrix in the fine quadratic form. This change preserves $C$, giving at most $h$ independent charge-pair factors of amplitude at most $3/(4L)$. Selecting $j$ factors costs at most $\binom hj(3v/4)^j$ times the common undivided maximum above. Thus, with $\varepsilon$ now the exceptional integral of that maximum in units of $Z_m$, the full unmodified terminal norm obeys
$$
 \operatorname{Stated}\ge
 (4/3-\lambda/L)^h(1-\varepsilon)
 -\varepsilon\,[(3/2)(1+3v/4)]^h .
 \tag{9}
$$
At bounded $v$, with $h\to\infty$ and $h/\beta^2\to0$, this again forces exponential growth. This argument uses the accretivity of $D'$ and makes no accretivity assumption on $D_m$ in the larger negative interval.

There is one sequence with the exact leading one-loop coefficient on which all three conclusions hold together. For each integer $r\ge2$ fix $b=b_{\rm pole}(1-1/r)$ and $m=-b/\beta$. Along the compatible family $N=2\cdot3^{7d}$ above, choose $d$ greater than the previous choice and large enough that (5) is at most $1/r$, (8) at fine distances at least $N/r$ is at most $N^{-2r}$, and (9) is at least $(5/4)^h$ for $h=6\lfloor\beta\rfloor\le n$. Such a choice exists at each fixed $r$ by the estimates just proved, including the strict-margin constants at that $r$. On the resulting sequence $-\beta m\to b_{\rm pole}$. The sum of the positive-degree coefficients in absolute value after removing the conditional contact tends to zero, the literal source norm diverges, and every macroscopically separated odd Gram of polynomial coefficient-sum growth tends to zero. The estimates are uniform over the indicated tests at each cutoff, so this choice handles them simultaneously. This strengthens the [one-loop contact counterexample][matching] for complete centered terminal sources. It selects bare masses; solving the signed Ward equation at those masses is a separate requirement.

The physical Ward denominator still requires a nonzero separated signed reading on the critical trajectory. The mass test in (6) measures the coarse contact contribution to the source norm. Its growing norm and the convergence on the smaller test classes above give no margin for the fitted Ward denominator.

The [exact finite replay](check_terminal_source_contact.py) checks contact removal on singular and nonsingular Gaussian histories, a matrix-valued contact in (6), and the two-history failure of mean contact subtraction. Internal AI review by OpenAI Codex's transfer reviewer checked the fine insertions, support and norm estimates, the older time-first result and the positive mass pin. The scope reviewer checked the uniform odd-word interpolation and the application of the common all-degree estimate up to the one-loop coefficient.

[pole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md
[separated]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_separated_sources.md
[matching]: ../continuum/X3_ONE_LOOP_POLE_CONTACT_HEAT_ESCAPE.md
[native]: ../continuum/X3_ODD_NATIVE_PROBE_ALGEBRA_AND_EVEN_WARD_ROUTE.md
[charge]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/continuum_20261124/verify_all_slabs.py#L59-L64
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[pr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/268
[donor]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L24
[kernel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md#L45-L93
[border]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_contractive_cofactors.md
[edge]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_canonical_real_edge.md
[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_canonical_spatial_pressure.md
[older]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_contact_norm.md
