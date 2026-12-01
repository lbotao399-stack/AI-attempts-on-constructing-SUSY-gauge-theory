# Order-\(g^2\) calibration of the unconditioned scalar mass projection

Use the [full compact first-block measure][root] on the original thermal \(N^4\) lattice, \(3\mid N\), with the first retained links \(B\) integrated over their entire compact domain. Keep the exact normalized 81-path kernel \(K_g(B\mid U)\), with fixed parameter \(\kappa>0\), the full lifted fine Pfaffian \(P_m(U)\), and the transported quadratic \(S_m(U)=I-Q_3L_m^{-1}Q_3^\dagger\). Write \(\nu_{m,g}\) for the joint law in the [first scalar root][root]. The marginal on the original fine links is exactly \(p_m(U)e^{-4S(U)/g^2}dU/Z\), with \(S=\sum_p(1-\operatorname{tr}U_p/2)\). The mass is the same in the fine weight and scalar projection.

This calculation identifies an \(O(g^2)\) contribution from the **coarse transport in the probe**, independently of any assumed weak-coupling expansion for the fine gauge marginal. No gauge action, dynamical weight, or Ward mass condition is changed to derive it.

## 1. Exact single-link attenuation

Let \(M_E(U)\) be the quaternionic arithmetic mean of the 81 fine path matrices for one retained oriented link \(E\). Set \(s_E=\|M_E\|\in[0,1]\). For \(s_E>0\), write \(J_E=M_E/s_E\in SU(2)\). Conditional on \(U\), the retained link \(B_E\) has the Haar tilt centered at \(J_E\) with concentration \(t_E=4\kappa s_E/g^2\). Let
\[
 Z(t)=\frac2\pi\int_{-1}^1e^{tv}\sqrt{1-v^2}\,dv,\qquad
 a(t)=1-\frac{4Z'(t)}{tZ(t)}\quad(t>0),\qquad a(0)=0 .
\]
The normalized gauge kernel is exactly as in the [kernel normalizer][norm]. On writing \(B_E=J_E V\), the law of \(V\) is conjugation invariant. The expected complete adjoint matrix is therefore scalar, and its trace is the mean of the adjoint character \(4v^2-1\) with \(v=\operatorname{tr}V/2\). Integrating \((e^{tv}(1-v^2)^{3/2})'\) gives \(t\,\mathbb E(1-v^2)=3\mathbb E v\). Consequently
\[
 \mathbb E[\operatorname{Ad}B_E\mid U]
       = a(t_E)\operatorname{Ad}J_E .
 \tag{1}
\]
When \(s_E=0\) the exact Haar average is the zero matrix, without selecting a polar direction. The inverse-link formula is the transpose of (1). The series of \(Z\) supplied by the exact normalizer gives
\[
 Z(t)-4Z'(t)/t
 = \frac{t^2}{4}\sum_{j\ge0}\frac{(t^2/4)^j}{j!(j+3)!}.
\]
In particular \(a(t)>0\) for \(t>0\), and \(a(t)<1\) follows from \(Z'(t)>0\). Their ratio is \(I_3(t)/I_1(t)\) in modified Bessel notation. The same radial integrals give \(\mathbb E(1-v)\le C/(1+t)\), by bounding the numerator with a Gamma integral and retaining \(1-v\le t^{-1}\) for a lower denominator when \(t\ge1\). Thus
\[
 a_g=a(4\kappa/g^2),\qquad
 1-a_g=\frac{g^2}{\kappa}+O(g^4).
 \tag{2}
\]

The retained links are independent under the conditional kernel given \(U\). The shortest coordinate path used in the mass probe contains no repeated retained link. Thus its conditional transport is the ordered product of (1) or its transpose, with the original spin seam signs. On flat fine fields every fine path for a retained edge has the same value, so \(s_E=1\). An \(\ell\)-edge coarse probe path then has exactly the attenuation \(a_g^\ell\), including on flat fields with nontrivial holonomies.

## 2. A definite leading difference between two scalar probes

At a fixed first retained site \(x\), put
\[
 G_{xy}(U,B;m)=\frac1{12}\operatorname{Re}\operatorname{tr}
              [(S_m)_{xy}\mathcal T_B^x(y,x)],\qquad
 \ell_{xy}=\text{number of coarse links in that path}.
\]
Let \(F(m)=\mathbb E_{\nu_{m,g}}\sum_y G_{xy}\) be the original projected scalar. Form a second scalar \(\widetilde F(m)=\mathbb E_{\nu_{m,g}}\sum_y a_g^{-\ell_{xy}}G_{xy}\), by compensating only the universal attenuation in (2). This is a different gauge-invariant probe and exactly the same joint law. For sufficiently small \(g\) the additional path factors fit inside the existing exponential resolvent locality reserve, uniformly in finite volume. In particular it has the same elementary gauge geometry on flat backgrounds except for removal of the kernel-induced attenuation.

Write \(q=1-a_g\). In the absolutely summed row one may use
\[
 1-a_g^{-\ell}=-\ell q+
       O\!\left(q^2(1+\ell)^2 a_g^{-\ell-2}\right).
\]
The remainder costs \(O(q^2)\) uniformly in the entire compact domain, by all-compact inverse decay of \(S_m\) for \(|m|\le1/5184\) and unitary path norms. This follows directly from the real Taylor formula in \(q\), with the geometric reserve strictly positive. Hence
\[
 F(m)-\widetilde F(m)
   =-q\,\mathbb E_{\nu_{m,g}}\sum_y \ell_{xy}G_{xy}(U,B;m)+O(q^2).
 \tag{3}
\]

We use the actual full marginal, not weak-coupling Gaussian comparison, to evaluate the leading expectation in (3). The [compact first-root proof][root] bounds the difference between the expectation of the unweighted row and its identity-field value by \(O(g^2(1+|\log g|/V)+e^{-cN})\), \(V=N^4\). The same proof applies to the row with the extra factor \(\ell_{xy}\). In the Neumann inverse expansion each term of order \(n\) has endpoints within \(C(n+1)\), so \(\ell_{xy}\le C'(n+1)\) is absorbed in the summable geometric tail, including for one mass derivative. The scalar term's first link-angle variation still vanishes by simultaneous color conjugation at identity, before summing endpoints. The same rooted loop sweeps, conditional coarse link second moments, and exact lifted Haar plaquette energy then give the same volume-uniform estimate. Changing the mass from \(m\) to zero on the identity-field weighted row costs \(O(|m|)\) by local inverse differentiation. Moving the thermal seam opposite the anchor before comparing it to periodic spin costs an exponentially small winding tail. We thus obtain
\[
 \mathbb E_{\nu_{m,g}}\sum_y\ell_{xy}G_{xy}
       =\sum_y\ell_{xy}G_{xy}(I,I;0)_{\rm periodic}
        +O\!\left(|m|+g^2\left(1+\frac{|\log g|}{V}\right)+e^{-cN}\right).
 \tag{4}
\]
No coefficient-level approximation of the original Wilson gauge law is used in (4).

## 3. The exact side-three free coefficient

At periodic identity links the full \(S_0\) is translation invariant on the coarse torus. Its normalized scalar spin-color trace in momentum is \(s(q)=\operatorname{Re}\operatorname{tr} S_0(q)/12\). It suffices to evaluate \(s(q_\mu e_\mu)\), since \(\ell_{xy}\) is the sum of the four one-coordinate shortest displacements. The other three zero coarse momenta project exactly onto fine constants in those directions. In one spin eigenbranch the remaining fine matrix is \(I-T\), where the three-by-three cyclic shift obeys \(T^3=zI\), \(z=e^{iq_\mu}\). The other spin branch conjugates \(z\). On this fiber the average \(Q\) is \(3^{-1/2}(1,1,1)\), and
\[
 Q TQ^\dagger=\frac{2+z}{3},\qquad QT^2Q^\dagger=\frac{1+2z}{3},\qquad
 Q(I-T)^{-1}Q^\dagger=\frac{2+z}{1-z}.
\]
For \(z\ne1\) the exact Schur identity gives \(S_0=(1+Q(I-T)^{-1}Q^\dagger)^{-1}=(1-z)/3\). The \(z=1\) value follows from the pinned formula, which stays nonsingular. Therefore
\[
 s(q_\mu e_\mu)=\frac{1-\cos q_\mu}{3}.
\]
Its one-coordinate finite Fourier coefficients are \(1/3\) at zero and \(-1/6\) at each unit displacement. If the coarse period is two the two unit coefficients combine, with displacement still one. Summing the four weighted coordinate displacements therefore gives, exactly for coarse side at least two,
\[
                   \sum_y \ell_{xy}G_{xy}(I,I;0)_{\rm periodic}=-\frac43 .
\]
The actual bare Wilson field and the full 81-site fermion average were used in this computation.

Combining (2)–(4), in the unchanged full compact first-block law one has
\[
 \boxed{\ F(m)-\widetilde F(m)
 =\frac{4g^2}{3\kappa}
   +O\!\left(g^2|m|+g^4\left(1+\frac{|\log g|}{V}\right)
                       +g^2 e^{-cN}\right).\ }
 \tag{5}
\]
The estimate is uniform for small \(g\) and \(|m|\le1/5184\), including \(|m|=O(g^2)\) on the logarithmic coupling scale. It shows that these two scalar prescriptions produce different values at the same candidate physical bare mass at an order that matters for additive tuning. Neither scalar prescription is thereby identified with the original thermal Ward determinant. An estimate comparing their roots additionally needs same-sea transversality on the unrestricted retained law. This calculation supplies a definite matching correction independently of that open derivative estimate.

For comparison, freeze \(U=I\) and integrate only the normalized retained gauge kernel. With periodic spin the deattenuated probe is exactly \(m/(1+m)\). The noisy probe at the same fixed fine field consequently has a root at \(-4g^2/(3\kappa)+O(g^4)\), with derivative \(1+O(g^2)\) there. The derivative statement follows by applying the same exponentially summable row bound to the explicit mass derivative, since the retained gauge kernel is mass independent when \(U\) is fixed. The numerical value is an effect of this projected probe even before averaging over fine gauge fluctuations.

## An exact compact polynomial transport comparator

The same normalization yields a second comparator with no polar division, even at a canceled average. For each retained forward edge put
\[
 b_{g,\kappa}(s)=s^2/a(4\kappa s/g^2),\qquad
 b_{g,\kappa}(0)=\frac{24g^4}{(4\kappa)^2}.
\]
This is the continuous extension since \(a(t)=t^2/24+O(t^4)\). For the inverse link use the same real weight. Let \(\mathcal A(M)\) be the real three-by-three matrix of \(v\mapsto MvM^\dagger\) on the normalized imaginary-quaternion basis. For \(s>0\) this is \(s^2\operatorname{Ad}J\), and at \(s=0\) it is zero. It is an exact quadratic polynomial in the quaternion coordinates. Equation (1), including its zero-average case, gives
\[
 \mathbb E[b_{g,\kappa}(s_E)\operatorname{Ad}B_E\mid U]
          =\mathcal A(M_E(U)).
\]
The inverse-edge version uses the transpose. The identities are covariant in both endpoint frames. On any simple probe path, therefore, multiplying each coarse transport by its displayed weight integrates the original coarse kernel to the exact ordered product of these fine polynomial maps. This operation leaves all fine dynamics unchanged and the resulting projected comparator is exactly independent of \(\kappa\) at all positive \(g\).

The new path insertions also obey compact uniform estimates. At \(0\le t\le8\), \(t^2/a(t)\) is bounded by continuity and strict positivity. Thus the single-link reweighting is \(O_\kappa(g^4)\) when \(t_E\le8\). At \(t_E\ge8\), \(a(t_E)\ge1-4/t_E\) gives \(b_{g,\kappa}(s_E)\le s_E^2+(2g^2/\kappa)s_E\). Hence the weights have uniform maximum at most \(1+O_\kappa(g^2)\) for small \(g\), which fits the same inverse path reserve. After the coarse integral the polynomial maps have norm at most one, retain their local finite-path support, and are regular at canceled averages. This comparator removes the explicit gauge observation parameter at the level of the exact first-block source identity. Its fine-law same-sea derivative still has the covariance against the full fine mass mark.

## Coordination and scope

Wilson–Majorana B08 under [Stage 45][stage]. Base main 1393f147044ca7e3357b55e805cbdd4beca172c6 and the complete unconditioned first-block measure from PR 183. Human operator liukn-thp. An OpenAI Codex research agent derived both calculations and the finite replays. An independent OpenAI Codex agent reviewed the exact normalization, axial free symbol, actual sea-law remainder and diagnostic obstruction.

The original projected scalar and the precisely deattenuated probe differ by the coefficient computed here. The physical thermal Ward matching and the unconditioned same-sea connected slope remain open. The [equal-action obstruction](b08_susceptibility_obstruction.md) tests what can be deduced from total plaquette susceptibility alone.

## Finite replay

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -I -B verify_b08_projection_noise.py
~~~

The script directly integrates the normalized character at five concentrations, then solves the complete \(3^4\) alias Schur fibers on a periodic coarse \(8^4\) torus. All four axial symbols agree with \((1-\cos q)/3\) to roundoff. The normalized noisy roots \(m/g^2\) converge to \(-1.77777778\) for \(\kappa=0.75\) and \(-1.06666667\) for \(\kappa=1.25\), as calculated. The exact offset under the full compact fine law is the separate analytic statement (5).

[root]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b74549346ffb0ab49cb829d180e1a5911ed7796f/n1/research/stage45_20261128/b08_compact_mass_root.md
[norm]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/kernel_normalization/exact_normalization.md

[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72
