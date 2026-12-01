# The absolute Pfaffian, the signed vacuum and the low singular spectrum on the full mass interval

Li Botao, human operator. OpenAI Codex, calculation. Wilson–Majorana B08/C14, [Issue 107][issue], continuing [1f9f36ec][input]. On the cubic thermal lattice let $V=N^4$, $3\mid N$, $N\ge36$, $\beta=4\log N$, $|m|\le1/2592$. The [November QCD Wilson stencil and vacuum coefficient][qcd] give the same one-flavor Wilson matrix $D_m$ on adjoint image links when the spin boundary is matched. Use the physical periodic spatial and antiperiodic temporal boundary here. If $P_m$ is the oriented Majorana Pfaffian divided by the fixed charge Pfaffian, $|P_m|=|\det D_m|^{1/2}$. Let $E$ be the sum of all fundamental plaquette defects $1-\operatorname{tr}_{\bf2}U_P/2$. Write $Z_{\rm g},Z_{\rm abs},Z_m$ for the probability-Haar integrals of $e^{-\beta E}$ multiplied by $1,|P_m|,P_m$ respectively. The last integral is strictly positive by the original thermal transfer.

## The log singular-value comparison

For every field and $1\le l\le N/4$ there is a sitewise gauge frame such that, writing $D'_m$ for its Wilson matrix and $D_m(I)$ for the flat matrix with the original seam,
$$
 V^{-1}\|D'_m-D_m(I)\|_1\le C\left(l^{-1}+l\sqrt{E/V}\right).       \tag{1}
$$
The norm is the sum of singular values. Partition each coordinate circle into intervals of lengths in $[l,2l]$; use all torus translations of this product partition. Cut the hops across its box boundaries in both matrices. This costs $CV/l$ since each oriented hop has bounded rank and norm. In each box rotate colors along the ordered-coordinate tree to its root. For an internal positive edge in direction $\mu$, the ordered path to its tail followed by that edge is changed into the ordered path to its head by moving this last step back across each later coordinate segment. There are at most $6l$ adjacent interchanges. Each introduces a conjugate of one actual fundamental plaquette or its inverse. Telescoping unitary products controls the adjoint link difference by a constant times the sum of the fundamental chords in this list. Multiplying by the fixed spin projectors and adding the reverse hop costs only a fixed trace-norm factor per chord. The seam sign multiplies the same hop in both matrices and commutes with every color rotation, including in boxes crossing the seam. The mass diagonal cancels.

Across all internal edges there are at most $CVl$ face occurrences. Averaging the partition over translations spreads each orientation uniformly among its $V$ faces. The resulting cost is at most $Cl$ times the sum of all chords. Its value divided by $V$ is at most $Cl\sqrt{E/V}$ by the exact squared chord $2(1-\operatorname{tr}_{\bf2}U_P/2)$ and Cauchy–Schwarz. At least one frame realizes the upper bound on the average. This proves (1).

Let $s_i$ be the ordered singular values of $D_m$ and $s_i^0$ those of $D_m(I)$, with complete multiplicity. Mirsky's trace-norm inequality gives $\sum_i|s_i-s_i^0|\le\|D'_m-D_m(I)\|_1$. At flat momentum $k\in[-\pi,\pi]^4$ put $y_\mu=1-\cos k_\mu$, $W=\sum_{\mu\;\mathrm{axes}}y_\mu$. The squared singular value is exactly
$$
 (m+W)^2+\sum_{\mu\;\mathrm{axes}}\sin^2k_\mu
 =m^2+2(1+m)W+
       2\sum_{\substack{\mu<\nu\\\mathrm{axis\ pairs}}}y_\mu y_\nu
 \ge m^2+c|k|^2 .                                                    \tag{2}
$$
The temporal half-shift gives $|k|\ge\pi/N$. Thus $V^{-1}\#\{i:s_i^0\le v\}\le C v^4$ for $0<v\le1$: when the count is nonzero $Nv\ge c$, and the number of lattice momenta in the ball is at most $C(1+Nv)^4$, with twelve spin/color entries per momentum. Integrating this count against $dv/v$ from zero to $r\le1$ bounds the flat logarithm lost to clipping by $C V r^4$.

For any probability with $\mathbb E E/V\le C_0/\beta$, use $l=\lfloor\beta^{1/4}\rfloor$ in (1). The singular-value logarithm clipped from below at $r$ is $1/r$-Lipschitz. With $r=\beta^{-1/20}$ this gives
$$
 \frac{\mathbb E\log |P_m|-\log P_m(I)}{V}
 \le C_{C_0}\bigl(\beta^{-1/4}/r+r^4\bigr)
 \le C'_{C_0}\beta^{-1/5}.                                        \tag{3}
$$
Here the Pfaffian logarithm uses half the sum of the singular-value logarithms. At a zero its unclipped value is $-\infty$, which preserves the upper bound. Another consequence at fixed $m\ne0$ and $0\le v<|m|$ is
$$
 \frac{\mathbb E\#\{i:s_i\le v\}}{V}
       \le \frac{C_{C_0}\beta^{-1/4}}{|m|-v}.                       \tag{4}
$$
Indeed each singular value in the count differs from its flat partner by at least $|m|-v$. This bounds spectral density even though a simple zero pair can occur on actual gauge backgrounds.

## The sign cost and relative entropy

Let $\mu$ be the pure Wilson probability and $\nu$ the absolute-Pfaffian probability. It obeys the energy assumption above: Jensen at half stiffness bounds $(\beta/2)\mathbb E_\nu E$ by $\log[Z_{\rm abs}(\beta/2)/Z_{\rm abs}(\beta)]$. Use $|P_m|\le e^{CV}$, $Z_{\rm abs}(\beta)\ge Z_m(\beta)\ge e^{-CV}Z_{\rm g}(\beta)$, and the [pure pressure ratio][pure] at the two stiffnesses. For the free Fock density $F(I,m)$ in the [fixed-mass signed pressure proof and sharper comparison][pressure], the flat thermal trace obeys $\|F(I,m)\|^N\le P_m(I)\le2^{6N^3}\|F(I,m)\|^N$. This uses the same oriented normalization and thermal spin trace as the Wilson determinant. The signed pressure comparison therefore gives, uniformly on the cap,
$$
 \left|\frac1V\log\frac{Z_m}{Z_{\rm g}}-\frac1V\log P_m(I)\right|
       \le C(\beta^{-1/5}+N^{-1}).
$$
For relative entropy $H(\nu\mid\mu)=\int\log(d\nu/d\mu)\,d\nu$ the exact identity and (3) yield
$$
 \boxed{\quad
 0\le\frac{H(\nu\mid\mu)+\log(Z_{\rm abs}/Z_m)}{V}
 =\frac{\mathbb E_\nu\log|P_m|-\log(Z_m/Z_{\rm g})}{V}
 \le C(\beta^{-1/5}+N^{-1}).\quad}                                \tag{5}
$$
Both summands are nonnegative. In particular $1-2\Pr_\nu(P_m<0)=Z_m/Z_{\rm abs}\ge\exp[-CV(\beta^{-1/5}+N^{-1})]$. This bounds the intensive cost of the sign, including at $m=-1/2592$. Its numerical value at a particular cutoff requires more input.

## The clipped partition and arbitrary Majorana insertions

Count singular values $\sigma_i$ once per skew pair of $CD_m$. The [separated-source identity](separated_low_pairs.md) uses $H_r=\prod_i\max(r,\sigma_i)$ and its partition $Z_{\rm clip}(r)=\int H_r e^{-\beta E}\,dU$. For $r=\beta^{-1/20}$ its normalized positive probability also obeys $\mathbb E E/V\le C/\beta$. Indeed $H_r\le e^{CV}$ and its partition dominates $Z_{\rm abs}\ge Z_m$; keep $r$ fixed when halving the stiffness. The proof of (3) bounds the *clipped* expectation $V^{-1}\mathbb E\log H_r$ by the same right side plus $V^{-1}\log P_m(I)$. Entropy of this clipped probability relative to pure Wilson gives
$$
 0\le\frac1V\log\frac{Z_{\rm clip}(r)}{Z_m}
       \le C(\beta^{-1/5}+N^{-1}).                                  \tag{6}
$$
For any smaller threshold this upper bound follows by monotonicity. At a fixed nonzero mass one may instead take any fixed $0<r\le\min(1,|m|)$: (2) removes the flat clipping cost and the remaining error is $C\beta^{-1/4}/r+C(\beta^{-1/5}+N^{-1})$.

In the absolute probability the logarithmic depth of its small pairs is $\log(H_r/|P_m|)=\sum_{\sigma_i<r}\log(r/\sigma_i)$ almost surely. For $0<u<r$, any $k\ge1$ and the threshold of (6),
$$
 \Pr_\nu(\#\{i:\sigma_i\le u\}\ge k)
 \le (u/r)^k\,Z_{\rm clip}(r)/Z_{\rm abs}.
$$
Indeed exponentiating that sum integrates to $Z_{\rm clip}(r)/Z_{\rm abs}$: the zero set of the analytic Pfaffian is Haar-null since it is nonzero at the flat field. For the original **undivided** integral with $2k$ orthonormal Majorana source rows the cofactor absolute value is at most the product of all but the $k$ smallest singular pairs. This is the exterior-power bound on the compressed skew covariance, continued polynomially through its zero pairs as in the linked proof. Multiplication by $r^k$ bounds it by $H_r$ everywhere. Thus (6) controls the supremum over every degree and every orthonormal frame, including field-dependent frames, *inside the integral*, after weighting degree $2k$ by $r^k$. A set of unnormalized rows costs its exterior Gram volume. This estimate at the signed denominator grows subexponentially in $V$; fixed-resolution source bounds need further estimates on their particular rows.

## Local spacetime curvature in the absolute probability

For bounded Lipschitz tests of any fixed collection of spacetime plaquette vectors $\sqrt\beta v_P$ transported to a common root, the pure pressure estimate in the [absolute spacetime theorem][abs] reads $V^{-1}\log\mathbb E_\mu e^{tF}\le t\mathbb E_{\rm Maxwell} f+C_f t^2+o(1)$, with $F$ the translation sum. Apply the entropy inequality with (5) at both signs of $t$, then let $t\downarrow0$. The absolute ensemble has the full local Maxwell curvature law, uniformly in $m$ here. The same proof on its positive-Pfaffian sector uses $\Pr_\nu(P_m>0)\ge1/2$: the original absolute probability of a nonzero empirical-mean deviation tends to zero by the pure exponential deviation bound and (5), hence so does the conditional probability. Translation invariance then determines the conditional one-copy mean. The signed **one-slice** laws and Ward contact use the distinct pressure derivatives in the [endpoint proof](endpoint_maxwell_ward.md).

The exact replay below the [packet index](README.md) checked 168 internal edges, 186 path interchanges on noncommuting links with the thermal seam, 1,875 rational free-symbol identities and 6,480 clipped cofactor bounds. The separate skew-frame replay also checked 128 rotated undivided coefficients, including exact zero pairs. Two distinct OpenAI Codex AI reviewers, `transfer_review` and `scope_review`, independently checked (1)–(6), the test domains and the companion endpoint argument.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1f9f36ec88cb439b351e016fddb02a575eda4c46
[qcd]: november_qcd_source_review.md
[pure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md
[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure_review.md
[abs]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/full_absolute_curvature_law.md
