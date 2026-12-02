# The first quadratic coupling coefficient of the compact Ward mass

Wilson–Majorana B08, Issue [#107][issue], input [30ef9caf][input]. Human operator Li Botao. Calculation by OpenAI Codex. The massive-QCD definition `Calibration.Transported` starts with the physical marker times the original density. The chiral SU(5) lemma `paid` assumes an admitted ferry and a paid test, and divides its marked integral by the same nonzero partition function. We use this prescription for the two clover insertions, both physical spin readings, the antiperiodic temporal gluino and the original signed Pfaffian. [QCD, lines 158–171][qcd] · [SU(5), lines 70–77][su5]

Fix a compatible period $N$, volume $V=N^4$, and bare mass in the [central expansion's domain][frac] with nonzero ordered Ward determinant. The bare coupling is $g>0$, $t=8V/g^2$ and $L=\log t$. Let $X$ collect the six raw canonical entries of $C,S,T$ after the common Laplace power is removed, and $A_N$ be the leading vacuum logarithm coefficient in the same units. Write $c^0,B,D$ for the coefficients of $L,1,g$ in $X/A_N$, converting the source's $t^{-1/2}$ to $g/\sqrt{8V}$. Then
$$
 \frac{X}{A_N}=c^0 L+B+gD+g^2 E L+O_N(g^2).
 \tag{1}
$$
The following differential formula computes each entry of $E$ from the original action and two-clover polynomial. It includes the constant gauge modes.

## The three contributions

In the source's central chart $p$ is the real three-by-four matrix of constant link quaternion vectors. Its squared Euclidean norm is $r^2$. Its quartic action polynomial $Q$ is the sum of all squared two-by-two minors. The normal Gaussian integrates the mean-zero fluctuation $v$. The vacuum density at the center is $J_0(0)p_m(0)>0$, with $J_0$ the leading Haar and normal Gaussian factor and $p_m$ the Berezin vacuum. For an original marked polynomial $p_O$, denote by $a_4$ the next even term of the [normal integration][frac], so the smooth marked amplitude after extracting the Gaussian power and $e^{-tQ}$ is
$$
 g^{-2}J_0(p)p_O(p,0,m)+a_2(p,m)+g^2a_4(p,m)+O_N(g^4).
$$
The coefficients inherit the corresponding canonical row multipliers. The center chart is fixed at this $N$. Taylor expansion after $v\mapsto gv$ is uniform there by the positive normal Hessian. The odd Gaussian coefficients vanish.

For a homogeneous polynomial $P$, $P(\partial_p)$ replaces each real quaternion entry by its coordinate derivative. At $p=0$ apply the following operators in the ordinary Euclidean component coordinates of the chart:
$$
\begin{aligned}
 J_0(0)p_m(0) E_O
 ={}& a_4(0,m)
 +\frac{1}{8V}\left[-\frac{r^4}{384}+\frac{5Q}{288}\right](\partial_p)a_2(0,m)\\
 &+\frac{1}{(8V)^2}
 \left[\frac{r^8}{983040}-\frac{7r^4Q}{368640}
       +\frac{7Q^2}{102400}+\frac{r^2\det(pp^T)}{153600}\right](\partial_p)
          (J_0 p_O)(0,0,m).
\tag{2}
\end{aligned}
$$
Here derivatives act before evaluation, including those of $J_0$. For an explicit finite Gaussian evaluation let $S_j$ be the degree-$j$ coefficient of $S(p,gv)$ in $g$ and $F_j$ the corresponding coefficient of the unscaled Haar and slice density times $p_O(p,gv,m)$. After the common normal power is extracted, integrate against the unnormalized Gaussian with exponent $-4S_2$ and with the factor $2^{9(V-1)}$ from converting $g^{9(V-1)}$ to the extracted normal power $(4/g^2)^{-9(V-1)/2}$. Its integral of
$$
 F_2-4S_3F_1+(8S_3^2-4S_4)F_0
$$
is $a_2(p,m)$. At $p=0$ both clovers vanish at $v=0$, so $F_0=F_1=0$ and the integral of
$$
 F_4-4S_3F_3+(8S_3^2-4S_4)F_2
$$
is $a_4(0,m)$. This follows by expanding the original exponent $-4S/g^2$. Disconnected vacuum terms are already present. Multiplying all raw entries and the vacuum by the same $1-kg^2$ shifts $E$ to $E-kc^0$. The Ward quotient below annihilates this shift. In particular, if $k$ is the ratio of the first ordinary vacuum Gaussian correction to the leading one at $p=0$, the connected ordinary loop subtracts $k a_2(0,m)$ and the quartic operator also acts on $a_2-kJ_0p_O$.

## Angular residues and the radial remainder

On the unit sphere $S^{11}$ the angular area pushed forward by $q=Q$ has density $\mathfrak l f(q)$ from [the toron calculation][angular]. Near zero,
$$
 f(q)=q^2/2+q^3/4+9q^4/32+O(q^5).
$$
For $\tau=tr^4$ the coefficients of $\tau^{-3},\tau^{-4},\tau^{-5}$ in the angular integral of $e^{-\tau Q}/\mathfrak l$ are $1,3/2,27/4$. Insertion of $Q$ differentiates this integral with $-\partial_\tau$. The angular leading coefficient for $\det(pp^T)$ at unit radius is $3/2$ at $\tau^{-5}$: Cauchy–Binet gives four squared triple minors and each has density $q^4/64+O(q^5)$ in the same units. Thus $4\cdot4!/64=3/2$. [Single-minor density][minor]

Average each jet over left and right orthogonal transformations. This preserves its angular integral even for a source distinguishing the time direction. Singular-value decomposition reduces an invariant polynomial to a symmetric polynomial in the squared singular values, since every sign and permutation of the singular values is available. Their elementary symmetric functions are $r^2,Q,\det(pp^T)$. The residue on the degree-four basis $r^4,Q$ is $(3/2,3)$; on the degree-eight basis $r^8,r^4Q,Q^2,r^2\det(pp^T)$ it is $(27/4,6,12,3/2)$. The two-clover jet vanishes on every rank-one array, so its invariant degree-eight component has zero $r^8$ coefficient. The differential functional in (2) acts on the original, unaveraged polynomial.

Indeed the Euclidean polynomial pairing $P(\partial_p)H(0)$ is invariant under these orthogonal transformations and is positive definite on each real homogeneous degree. On monomials it vanishes for unequal powers and equals the product of factorials for equal powers. Pair the two polynomials in square brackets in (2) against the respective invariant bases using this rule. The resulting two vectors are exactly the residues just computed. Since an invariant functional has the same value on a jet and its orbital average, this proves (2) for every orientation of the marked row. [Exact polynomial replay](check_compact_ward_quadratic_residues.py)

For a degree-$k$ jet the radial substitution gives $t^{-(12+k)/4}\tau^{(12+k)/4-1}d\tau/4$. A logarithm comes from the angular power $\tau^{-(12+k)/4}$. At order $g^2L$ this selects degree zero of $g^2a_4$, degree four of $a_2$, and degree eight of $g^{-2}J_0p_O$. The vacuum contributes $\mathfrak l/4$ times its central density. All center copies have identical ratios by the adjoint center symmetry of the original regulator. The radial factors relative to that same vacuum are $1$, $t^{-1}/g^2=1/(8V)$, and $t^{-2}/g^4=1/(8V)^2$.

For the error, take a radial cutoff equal to one near zero. Pair antipodes to remove odd jets. In $r\ge t^{-1/4}$ the angular expansion after its leading term bounds the even ordinary remainder of degree at least six by $C_N r^6\tau^{-4}$. The harmonic remainder of degree at least ten vanishes to second normal order on the rank-one sphere because it still contains two clovers (each subtracted homogeneous term has this vanishing). Its first angular term is of order $\tau^{-4}$ and the error is bounded by $C_Nr^{10}\tau^{-5}$. These estimates use the smooth compact angular rank-one locus with six nondegenerate normal coordinates, including a uniform finite number of angular derivatives of the Taylor remainders at fixed $N$. After multiplication by $r^{11}$, and by $g^{-2}$ for the harmonic term, both error bounds are $O_N(t^{-4}r)$. Their leading angular terms are integrable at zero and feed the finite part in (1). For $r<t^{-1/4}$ the corresponding remainders and the leading exterior terms integrated down to zero cost $O_N(t^{-9/2})$. Nonresonant lower jets give the previous logarithmic, finite and fractional terms and an $O_N(t^{-4})$ error after their first tails are integrated. The variation of $g^2a_4$ from its central value costs $O_N(g^2t^{-3})$. Smooth stationary integration away from the centers gives its finite part and an $O_N(g^2)$ relative error. Thus the error in (1) is bounded before division by $L$.

## A nonzero scalar contribution from the temporal seam

At $m=0$ the source's equation (6) gives the unnegated Clifford and color trace with weights $24$ for the spatial triple and $-8$ for each time triple. The ordered scalar row uses $-\operatorname{tr}(\mathrm{sink}\,G\,\mathrm{probe})$, as in the [source implementation][spin]. The Majorana identity $C^{-1}\gamma_\mu^TC=-\gamma_\mu$ gives $C^{-1}\Gamma_B^TC=-\Gamma_B$ for a clover bivector by reversing its two Clifford factors. Its weights are $-24$ and $+8$, respectively. The electric scalar trace cancels within each triangle. The common spin-frequency factor in equation (6) there is $a(a^2-b^2)$; all weights here refer to the angular polynomial with that factor and the common source multipliers extracted. [Wilson spin calculation][frac]

For a unit array, write $D_0$ for the squared determinant of the three spatial columns. The full scalar angular polynomial is $-8(4D_0-\det(pp^T))$. For rank three, its complementary unit null vector in four dimensions has squared temporal component $D_0/\det(pp^T)$. Conditional on the singular values, the time row of the right singular frame is uniform on $S^3$. Distinct squared components have joint mean $1/24$, and each squared component has mean $1/4$. Indeed their fourth moment is three times the mixed moment by rotations of two coordinates, and the square of the sum of the four squared components is one. Writing $p_0$ for the time column, the conditional averages are consequently
$$
 \langle D_0\rangle=\det(pp^T)/4,\qquad
 \langle |p_0|^2D_0\rangle=\det(pp^T)/24,\qquad
 \langle |p_0|^2\det(pp^T)\rangle=\det(pp^T)/4.
$$
The identities extend by continuity. The isotropic degree-two density factor kills the triangle sum exactly. Its $|p_0|^2$ multiple averages to $2\det(pp^T)/3$, hence has octic residue $+1$. This also follows by applying the degree-eight operator in (2) to the unsymmetrized triangle polynomial. The bare temporal Fourier factor is nonzero at the physical reading: with $h=1/N$ and $u$ the antiperiodic temporal frequency, $a(a^2-b^2)=h^3/(8\sin^2(u/2))$. The antiperiodic second-difference Green function gives $N^{-1}\sum_{u\;\mathrm{thermal\ frequencies}} e^{iuj}/\sin^2(u/2)=N-2j$ for $0\le j\le N$, including $j=N/3$. This follows by taking the second difference of the affine sequence and checking its jump at zero with the antiperiodic extension.

In physical-angle units the quadratic temporal and spatial coefficients of the relative central vacuum density tend respectively to $d_t-1/3$ and $d_s+1/3$ by [the vacuum Hessian][bound]; for differentiation in the quaternion chart each is multiplied by $(2N)^2$. Thus the angular factor for this specific product of the quadratic vacuum density and the full scalar degree-six spin term tends, in physical-angle units, to
$$
 d_t-d_s-\frac23
 =-\frac23-\sum_{n\in\mathbb Z^3\setminus\{0\}\;\mathrm{momenta}}
 \frac{8\coth q-4/q}{3\sinh q},\qquad q=2\pi|n|.
$$
It lies strictly between $-0.73102338595296417919$ and $-0.73102338595296417918$. For the coordinate shell $k=\max |n_i|\ge1$ there are at most $26k^2$ terms; each is positive and smaller than $16e^{-6k}$ by $q\ge2\pi k$. Summing through $k=10$ with outward interval arithmetic gives the quoted enclosure. The electric triangle term gives zero even with this density. Other octic terms include the fourth inverse variation and the variation of the clovers. Their signs enter the complete (2).

## The measured mass

Use the source's scaled quotient $\mathscr R=-\det(S,T)/\det(C,T)$ and set its argument to $c^0+B/L$. Keeping the full rational expression in $L$ at both lower coupling powers gives
$$
 \lim_{g\downarrow0}\frac{1}{g^2}
 \left[\mathfrak m_N-\frac1N\mathscr R(c^0+B/L)
 -\frac{g}{NL}D\mathscr R_{c^0+B/L}[D]\right]
 =\frac1N D\mathscr R_{c^0}[E].
 \tag{3}
$$
Indeed $\mathscr R$ is homogeneous of degree zero in the raw entries. Inserting (1) divided by $L$ gives a quadratic Taylor error $O_N(g^2/L^2)$ from the fractional insertion, and $O_N(g^2/L)$ from the bounded raw remainder. A first-order truncation of the rational term in $1/L$ leaves terms $g/L^2$ that dominate $g^2$. The value and sign of the **full** right side of (3), and the estimate on the required running-coupling family, remain open. B08.3.3 requires the physical lower-side sign there.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/30ef9cafee079b2ccc0cee05feab63dc65b0faeb
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[frac]: ../../stage45_ordered_physical_ward_20261128/compact_toron_ward_first_fractional.md
[angular]: ../../stage45_ordered_physical_ward_20261128/compact_toron_fractional_term.md
[spin]: ../../stage45_ordered_physical_ward_20261128/verify_toron_scalar_cancellation.py
[minor]: ../../stage45_ordered_physical_ward_20261128/toron_continuum_fractional_cancellation.md
[bound]: compact_ward_fractional_bound.md

OpenAI Codex internal reviewers `scope_review` and `transfer_review` checked the angular and radial expansion and the rational subtraction. A direct replay of the signed source on spatial and time triads fixed the overall scalar sign. `transfer_review` independently verified the corrected sign against the ordered Majorana contraction. Run `python3 -IB check_compact_ward_quadratic_residues.py`.
