# Wilson staple concentration under the complete Majorana and Ward weights

Wilson–Majorana B08.3.3, [Issue 107][issue], PR 268 input [fe44ae93][input]. Human operator Li Botao. OpenAI Codex, calculation. Use the [November QCD marked density][qcd] and [chiral marked readout][chiral] with the original Majorana cofactor. The physical gauge action, spatial sum, both histories and the antiperiodic seam are those of the [original Ward observable][original]. The following estimates apply at $\beta=4\log N$ for every $N\ge36$ divisible by three, including odd periods.

## One-link estimate relative to the complete marked norm

Freeze every gauge link except one. Its six fundamental Wilson staples determine a nonnegative length $r\le6$ and an aligned quaternion coordinate $x\in[-1,1]$. Their contribution to the sum of the six plaquette half-traces is $rx$. The original pure Wilson conditional is $d\nu_s\propto e^{sx}dU$ with $s=\beta r$. Set $y=s(1-x)$, the excess Wilson action of this link above its conditional minimum. At $r=0$ take $y=0$.

Let $F$ be any one original undivided separated Ward row, its linear combination, the oriented vacuum Pfaffian, or the full undivided numerator or denominator on two independent histories with the other history fixed. On the varied link $F$ is a quaternion polynomial of degree at most five. Indeed each bond has two spin copies of an adjoint rotation. Every exterior minor of one copy is constant or linear in that rotation, so their product has quaternion degree at most four. The two separated clover leaves cannot share an edge and add at most one. The [finite-link proof][link] allows singular Wilson matrices and the complete marked sum. For the two-history determinant each history still carries only one row in each summand.

For the conditional probability weighted by $|F|^2$, the mean of $y$ is at most $C$, the largest root of
$$
64u^6-2496u^5+34320u^4-205920u^3+540540u^2-540540u+135135,
\qquad
\frac{16820970077828}{10^{12}}<C<\frac{16820970077829}{10^{12}}.        \tag{1}
$$
If the mark is identically zero on a conditional fiber, use the undivided inequality, with zero on both sides. The constant is sharp for the entire degree-five polynomial space over unrestricted staple strengths.

To prove (1), write the three imaginary quaternion coordinates as $\sqrt{1-x^2}$ times a unit vector on the two-sphere. Resolve the angular polynomial into spherical harmonics of degrees $0\le\ell\le5$. In each angular component it has the form $(1-x^2)^{\ell/2}p(x)$, $\deg p\le5-\ell$, by the harmonic decomposition of homogeneous polynomials. The Haar radial measure has density proportional to $\sqrt{1-x^2}$. Angular orthogonality reduces the squared reading to a sum of squared components. For $s>0$ each component in the variable $y$ has density proportional to
$$
 |p(1-y/s)|^2 y^{\ell+1/2}e^{-y}
 (1-y/(2s))_+^{\ell+1/2},\qquad y\ge0 .
$$
Removing the last, decreasing factor increases the mean of $y$: the average of the product of its difference and the difference of $y$ on two independent draws is nonpositive. For the remaining gamma weight, the maximum of the quotient is the largest eigenvalue of multiplication by $y$ compressed to polynomial degrees through $5-\ell$. In the monomial basis the two Gram matrices have entries $\Gamma(i+j+\ell+3/2)$ and $\Gamma(i+j+\ell+5/2)$ for $0\le i,j\le5-\ell$. Their determinant equation is the orthogonal polynomial of degree $6-\ell$: at a root the product of $y$ minus that root with the quotient eigenvector is orthogonal to the whole lower-degree space. These are the generalized Laguerre polynomials for the indicated gamma weight. The sector polynomials are proportional to the successive derivatives of the degree-six polynomial in (1), by differentiating the Laguerre formula. Interlacing puts the largest root in the radial sector. The [rational check](check_marked_staple_concentration.py) tests the inertia of all six matrix pencils at both ends of the bracket. For sharpness in the radial sector take the degree-six polynomial divided by $y-C$, evaluated at $y=s(1-x)$. Dominated convergence as $s$ increases removes the cap in its quotient.

There is also a bound for the **absolute** mark, including the actual absolute Pfaffian and the total variation of either complete two-history determinant. The mean of $y$ under $|F|d\nu_s$ divided by its mass is strictly below $29$. In each antipodal pair of angular directions write the two values as $A(x)\pm\sqrt{1-x^2}B(x)$. The even and odd powers give $\deg A\le5$, $\deg B\le4$. The mean of the absolute values lies between one half and all of $|A|+\sqrt{1-x^2}|B|$. The two summands reduce to $|p(y)|y^\alpha e^{-y}$ times a decreasing cap $(1-y/(2s))_+^\alpha$, with $\alpha=1/2,1$ respectively. Removing the cap increases the mean of the increasing function $(y-28)_+$.

For any polynomial $p$ of degree at most five and $y\ge28$, its Legendre reproducing kernel on $[1,7]$ gives
$$
 |p(y)|\le6(2y/3)^5 e^7
        \int_0^\infty |p(u)|u^\alpha e^{-u}du .
$$
The interval kernel has coefficient $(2j+1)/6$ at degree $j$, with sum six. Its interval factor has absolute value at most one, and its exterior factor at $(y-4)/3$ is at most $(2y/3)^5$ by the integral formula for Legendre polynomials. On the integration interval $u^\alpha e^{-u}\ge e^{-7}$. Since $y^\alpha\le y$ above 28, the gamma-weighted mean of $(y-28)_+$ is at most
$$
 6(2/3)^5\frac{28^6 e^{-21}}{(1-6/28)^2}<\frac12.
$$
Here $y^6\le28^6\exp(6(y-28)/28)$ on the tail. Restoring the cap and pairing the absolute values costs at most two. The resulting mean of $y$ is strictly below $28+1=29$.

## Extensive tails in one or both histories

Under either conditional marked probability use its corresponding constant $C$ from (1) or $29$. For $F=1$ the degree-zero gamma quotient gives $C=3/2$. For $0\le\lambda<1$, the derivative of the logarithm of the conditional exponential moment of $y$ is the mean of $y$ with staple strength $(1-\lambda)s$ and the same polynomial $F$. Applying its mean bound to $(1-\lambda)y$ and integrating gives
$$
 \mathbb E_{\rm marked}\exp(\lambda y)\le (1-\lambda)^{-C}.
$$
For links sharing no plaquette, the other selected values of $y$ are fixed during each one-link conditional integration. Applying the undivided inequalities successively under the conditionally product **pure Wilson** measure bounds the exponential moment of their sum by $(1-\lambda)^{-C}$ per selected link. The mark can depend jointly on all the selected links.

Colour a link by its direction and the sum of its three transverse site coordinates modulo three. The torus is periodic in this colour since $3\mid N$. No plaquette contains two links of the same colour. There are twelve colours with $V/3$ links each for $V=N^4$. Applying Hölder with exponent twelve to the colour factors, then optimizing exponential Markov with $\lambda=1-C/a$, gives for $a>C$
$$
 \Pr_{\rm marked}\!\left(\sum_{\substack{e\\\mathrm{links}}}y_e>4Va\right)
 \le \exp\!\left[-\frac V3\big(a-C-C\log(a/C)\big)\right].           \tag{2}
$$
This statement uses the original pure Wilson probability weighted by $1$, $|F|$ or $|F|^2$ with the corresponding constant. It is valid for one chosen history under the joint marked probability by freezing the other history first. Thus the fraction of the original **absolute** Ward kernel omitted when restricting both histories to the complementary event is at most twice (2) with $C=29$. It retains all cancellations within the marked polynomial before taking its absolute value.

There is an absolute error estimate in the original **signed vacuum units** for $-1/2\le m\le1/2592$. Keep both independent histories with mean $y_e$ at most 144. Write $B_N$ for the sum over the terms of the original two-history determinant of the absolute numerical coefficient times the supremum of the product of its four external source-row norms. Keep all original spin sums, clovers and centered shifts in this sum. The [signed mass comparison and cofactor estimate][floor] give $Z_m/Z_{\rm g}\ge(1+m)^{6V}$ and the pointwise norm of each two-source cofactor at most $(8+m)^{6V-1}$ times its two row norms. In units of $Z_m^2$ the two-history integrand against pure Wilson probability therefore costs at most $4\cdot15^{12V-2}B_N$. For the pure Wilson probability use $\lambda=7/8$, $C=3/2$ in the colour estimate. The union over either excluded history costs at most $2\exp[-V(42-(\log8)/2)]$. Consequently
$$
 \frac{|P-P_{\rm retained}|}{Z_m^2}\le 8B_N e^{-8V},
 \qquad
 \frac{|\widehat\delta-\widehat\delta_{\rm retained}|}{Z_m^2}
             \le 8B_N e^{-8V},                                         \tag{3}
$$
with each determinant's own $B_N$. Indeed $42-(\log8)/2-12\log15>8$. The retained quantity is the original unnormalized integral with the two indicators inserted, with the original vacuum in (3). This is an absolute error at the prescribed running stiffness.

The restriction still admits nonflat fields. For instance use the periodic link $U_2(x)=\exp(2\pi i x_1\sigma_3/3)$ with all other links equal to identity. The plaquette half-trace in the $(1,2)$ plane is $-1/2$ and the other five orientations have half-trace one at each site. The six incident parallel transports relative to each link in directions 1 and 2 have four unit phases and the conjugate pair $e^{\pm2\pi i/3}$, hence $r=3$, $x=1$. The other links have $r=6$, $x=1$. Every $y_e$ is zero although $E=3V/2$. The signed Ward numerator on the retained set at $t=N/3$ is still to be bounded from above by a strictly negative margin exceeding the error in (3).

Distinct internal OpenAI Codex reviewer `scope_review` isolated the degree-six root by a separate Sturm calculation, supplied the absolute-mark bound of 29, checked the signed-vacuum exponent and replayed the finite tests. Run `python3 -IB check_marked_staple_concentration.py` from this directory.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/fe44ae9327ac26feaff3bd07a732de9691d3f89a
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L167-L171
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[original]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f8a66b7bac4860f046683220c4a23f2fb3bf5db2/n1/research/cliff40_20261126/15/b08_numerator_conditioning/mass/sources/original_condition.md#2-the-condition
[link]: finite_wilson_link_cubature.md
[floor]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_tuning_existence_20261128/inputs/wilson_mass_normalization.md
