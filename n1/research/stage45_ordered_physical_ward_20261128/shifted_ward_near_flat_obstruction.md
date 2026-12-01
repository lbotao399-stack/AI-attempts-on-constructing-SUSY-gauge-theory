# Near-flat inverse and Ward-reference obstructions at the shifted Wilson mass

Keep the original Wilson–Majorana lattice on \(N^4\), periodic gauge links, antiperiodic temporal spin, the full clover probe \(\chi(0)\), both Ward traces, and \(t_{\rm s}=N/3\). Take \(g_N^2=K_0/\log N\), and put
\[
 m_N(z)=-\alpha_*g_N^2+z/N,\qquad |z|\le M ,
\]
where \(\alpha_*>0\) is the [Wilson transverse coefficient][thermal]. Two different near-flat estimates fail at this scale.

1. There are literal compact links approaching identity, with nonzero clovers and maximum plaquette chord \(O(g_N^2)\), for which the original fine Wilson matrix at \(m_N(z)\) has corank at least four. Nonsingular links arbitrarily close to them have arbitrarily large inverse. A fixed-depth positive fermion pin can remain uniformly gapped there, and the exact terminal Schur matrix recovers all these zeros.
2. The complete flat Gaussian Ward reference, at the shifted bare mass **without** a renormalized fermion covariance, has exponentially small canonical determinant uniformly over every commuting flat holonomy. The necessary residual mass width for a flat comparator with nonvanishing canonical determinant is \(O(N^{-1})\).

These results concern deterministic background or reference estimates. They do not provide a probability of a small physical Ward determinant in the original interacting gauge measure.

## Exact covariant background on the shifted mass

Use \(J_a v=e_a\times v\), with the SU(2) lift chosen so that its adjoint rotation is \(e^{\theta J_a}\). Set \(u=-m_N(z)>0\) for sufficiently large \(N\), and choose
\[
 1-\cos\theta=u,\qquad \eta=\pi/N .
\]
Take constant links with
\[
 \operatorname{Ad}U_0=e^{\eta J_3},\qquad
 \operatorname{Ad}U_1=e^{\theta J_1},\qquad
 \operatorname{Ad}U_2=e^{\theta J_2},\qquad U_3=I .
 \tag{1}
\]
Each SU(2) lift is on the branch near identity. Set \(v_\pm=(e_1\pm i e_2)/\sqrt2\). On the spatially constant fermion modes with \(p_0=\pm\eta\), the time shift eigenvalue is exactly one on \(v_\pm\), since \(J_3v_\pm=\mp i v_\pm\). This uses the true AP momenta and the actual compact temporal links. The temporal Wilson and kinetic terms both annihilate those modes.

For \(i=1,2\), write \(P_i\) for the projection onto the real \(e_i\) axis in adjoint color. The spatial Hermitian part is \(u(2I-P_1-P_2)\), equal to \(u I\) on the \(v_\pm\) colors. The spatial kinetic part is
\[
 \sin\theta\,(\gamma_1 J_1+\gamma_2 J_2).
\]
On \(v_+\otimes\psi\) it is \(\sin\theta\, e_3\otimes(i\gamma_1-\gamma_2)\psi/\sqrt2\), and on \(v_-\) the corresponding conjugate is used. The two kernels in spin are the eigenspaces of \(\gamma_1\gamma_2\) of eigenvalues \(+i,-i\), respectively. Both have dimension two. Since \(m_N(z)+u=0\), this gives four independent exact zeros of the original fine Wilson matrix. There is no projection or expansion in this calculation.

Use the normalized fundamental chord \(d(V,I)=\sqrt{2(1-\operatorname{tr}_{\bf2}V/2)}\). For SU(2) quaternions the commutator chord is twice the norm of the cross product of their imaginary parts, by subtracting the products in the two orders. It follows that
\[
 d(U_{12},I)=u,\qquad
 d(U_{01},I)=d(U_{02},I)=2\sin(\theta/2)\sin(\eta/2).
 \tag{2}
\]
The other planes are flat. For the four positively oriented \(12\)-clover leaves the mean of their quaternion imaginary parts is exactly \(\tfrac12\sin^2\theta\,e_3\). To see this, conjugate the second link by the first before multiplying by the inverse second link. With \(c=\cos(\theta/2), s=\sin(\theta/2)\) the first leaf has imaginary part \(s^2\sin\theta\,e_1+cs(\cos\theta-1)e_2+cs\sin\theta\,e_3\). The other leaves rotate its in-plane part successively by \(\pi/2\), leaving the last component fixed. The clover is therefore nonzero in the original fixed normalization. The configuration has pointwise links \(O(g_N)\) and all plaquettes \(O(g_N^2)\) from identity. Its exact Wilson gauge exponent is
\[
 \frac4{g_N^2}\sum_p \operatorname{price}(U_p)
 =\frac{2 N^4 u^2}{g_N^2}
       +\frac{8N^4 u}{g_N^2}\sin^2(\eta/2).
 \tag{3}
\]
It can be very strongly suppressed by the measure. The construction establishes a uniform deterministic counterexample, not a lower bound on its probability.

At such a background the full Majorana matrix \(C D_W\) has corank at least four. Its vacuum Pfaffian and every complementary two-coordinate Pfaffian minor vanish. Therefore the complete unnormalized two-clover two-gluino source coefficients vanish, including both Ward traces and all central time shifts. A pointwise division to form the normalized physical Ward quotient is invalid here. One need not restrict the observation to an exactly singular configuration. Vary only \(\theta\) in (1) so \(1-\cos\theta=u+\epsilon\) while keeping the bare mass fixed. The same four vectors have exact Wilson eigenvalue \(\epsilon\). One can take arbitrarily small nonzero \(\epsilon\) on nonsingular backgrounds, since the determinant as a function of \(\theta\) is analytic and not identically zero. At \(\theta=0\) the remaining pure temporal twist is constant Abelian, and a real free Wilson zero would require all sine components zero and \(m=-2j\). It does not occur at this small negative mass. Thus \(\|D_W^{-1}\|\ge|\epsilon|^{-1}\) on nonsingular backgrounds inside the same asymptotic near-flat domain.

## A gapped pin transports these zeros to its Schur output

Let \(Q\) be the actual fine-to-terminal product of the normalized Majorana maps at any fixed depth, and \(a>0\) its effective Gaussian pin coefficient. Choose the retained gauge history near identity, for example all intermediate links equal identity. The Wilson plus pin internal operator \(L=D_W+aQ^\dagger Q\) is uniformly invertible at the backgrounds (1) for large \(N\). At identity this is the fixed-cell Poincaré and pin gap, uniform in volume at fixed depth. A change of every fine link by \(O(g_N)\) perturbs the nearest-neighbor Wilson matrix in operator norm by \(O(g_N)\) and the fixed-path coisometry by \(O_k(g_N)\). The latter follows from the bounded path lengths and bounded row and column incidences at fixed depth. The bare mass also tends to zero. The positive real-part gap and local Pfaffian orientation therefore persist.

The retained Schur matrix at those same exact backgrounds is
\[
 R=aI-a^2 QL^{-1}Q^\dagger .
\]
Its kernel is canonically isomorphic to the bare one. If \(D_W\phi=0\), then \(L\phi=aQ^\dagger Q\phi\) implies \(R(Q\phi)=0\), and \(Q\phi=0\) would contradict invertibility of \(L\). Conversely, if \(R\chi=0\), then \(\phi=aL^{-1}Q^\dagger\chi\) satisfies \(Q\phi=\chi\) and \(D_W\phi=0\). This uses the literal pin and full retained variables. At fixed history the gapped vacuum coefficient and all its bounded source derivatives thus coexist with an exact singular terminal operator, even as the background approaches identity. A proof that uses their volume-uniform gap to divide the unpinned physical integral needs an additional measure and source estimate.

## Flat holonomy does not repair an unmatched physical mass

The other obstruction concerns the full ordered Gaussian Ward reference at a flat commuting field, with the exact Wilson propagator and linear clovers. It includes either the ordinary zero-mode omission or the additional constant harmonic exterior clover covariance from the compact central reference. Write \(b\) for the small real mass in this comparison propagator, \(r=N|b|\ge1\), and \(k\) for a charged or neutral spatial momentum shifted by the flat holonomy. Let \(c_i^{\rm ref},s_i^{\rm ref},\tau_i^{\rm ref}\) refer to the relative weak-coupling channels, with the common \(g^2\) already divided out. Then, uniformly in the flat angles,
\[
 \max_i N^4|c_i^{\rm ref}|\le C e^{-c r},\qquad
 \max_i N^5(|s_i^{\rm ref}|+|\tau_i^{\rm ref}|)
     \le C(1+r)e^{-c r}.
 \tag{4}
\]
The constants hold on a fixed sufficiently small interval of \(b\) of either sign. The reference is the complete two-clover Wick correlation, not the bare evaluation of clover at a flat field.

Write \(B=1+b+W_s(k)>0\) and
\(\cosh E_f=1+[(b+W_s)^2+\sum_i\sin^2 k_i]/(2B)\). Then \(E_f\asymp |b|+|k|\) on the centered spatial Brillouin zone with uniform constants. Near zero use \(W_s=O(|k|^2)\), \(\sum_i\sin^2 k_i\asymp|k|^2\), and
\(b^2\le2(b+W_s)^2+2W_s^2\). On the complement the Wilson doublers stay gapped. Twisted temporal winding denominators are bounded below by \(1-e^{-NE_f}\ge c_0>0\) when \(r\ge1\), including all AP and holonomy phases. In the separated mixed-time fermion inverse, the scalar numerator \(B-\cosh E_f\) and the spatial sine vector are \(O(|b|+|k|)\). They cancel the pole factor \(1/\sinh E_f\); the temporal vector term arises as a central time derivative and cancels it as well. Thus the time propagator at \(t_{\rm s}+O(1)\) is bounded by \(C e^{-c(r+N|k|)}\), and its central difference by \(C(|b|+|k|)e^{-c(r+N|k|)}\).

For the gauge line, the exact four-leaf clover symbol is
\(i\cos(p_\mu/2)\cos(p_\nu/2)(\widehat p_\mu A_\nu-\widehat p_\nu A_\mu)\).
At nonzero spatial modes the separated gauge curvature kernel in a fixed pair of planes has bound
\(C N^{-1}(1+N|k|)^q e^{-cN|k|}\) for fixed \(q\), and its central time difference has one extra \(N^{-1}\). Near the exceptional charged zero spatial integer mode \(\theta_s/N\), let \(\rho^2=|\theta_s|^2+\theta_0^2\) use centered flat angles. The gauge scalar time pole has denominator \(\cosh(NE_g)-\cos\theta_0\asymp\rho^2\), with \(\sinh E_g\asymp|\theta_s|/N\). The separated scalar kernel is \(O(N/\rho^2)\); its central difference is \(O(1/\rho)\) by the difference of the two winding cosh factors. Each same-kind electric or magnetic clover contraction has two spatial momentum factors after the local temporal contacts are removed. A mixed contraction has a spatial factor and a temporal difference. These cancel the exceptional small denominators and give the same \(O(N^{-1})\) time covariance and \(O(N^{-2})\) time difference. For the mixed time derivative once more, use \((\partial^c)^2G_g=\sinh^2(E_g)G_g\) at separated times. The neutral omitted mode gives the known finite electric constant, and the compact harmonic addition is likewise a time constant of order \(N^{-1}\). These claims follow from the complete twisted time products in [the flat-holonomy calculation][holonomy], including the order of the temporal shifts.

The spatially summed source has normalization \(N^{-3}\sum_k\) and pairs the opposite spatial momenta. The above exponentially weighted sums are bounded uniformly in the shifted momentum grid. For \(\tau_i,s_i\) distribute the central product difference by using the average of one factor and the difference of the other at the two shifted times. This gives (4), with the vector and mixed clover factors kept. The uniform estimate also holds for any normalized probability mixture of these flat references, and for a signed mixture at the corresponding cost of its total variation. One averages the six amplitudes before forming the determinant.

In particular,
\[
 N^9|\delta^{\rm ref}|
 \le C(1+r)e^{-2cr}.
 \tag{5}
\]
Taking \(b=m_N(z)\) produces a uniform \(e^{-c'N/\log N}\) suppression on \(|z|\le M\). Exact holonomy integration does not alter this exponential obstruction to an unmatched Gaussian mass. More generally a positive fixed lower margin for the canonically normalized determinant in such a reference requires \(N|b|=O(1)\). Even a residual \(b\) of order \(g_N^3\) with a nonzero coefficient can make (5) vanish. No assertion is made that a specific compact mass error has this value.

The [fixed-depth compact conditional mass expansion][conditional] fixes the leading shift in its own scalar channel, and an auxiliary stiffness can calibrate that shift to \(\alpha_*\). A remainder \(O(g_N^3)\) from that calculation alone cannot supply the \(O(N^{-1})\) mass precision required by (5). In a quasifree comparator canonically rescaled over a fixed blocking factor \(L\), the period becomes \(N/L\) and a residual mass is multiplied by \(L\), so the product \(N|b|\) is unchanged. A comparison to this quasifree family must establish the residual mass-width estimate alongside the right leading \(g^2\) coefficient. The exact kernel construction gives a separate obstruction to proving the comparison by a deterministic inverse bound on all near-flat histories.

The low thermal Fourier mode already gives the corresponding analyticity obstruction to a finite-order mass insertion. At the center and at momentum \((\pi/N,0,0,0)\), the two scalar spin resolvents are
\[
 \left(b+1-\cos(\pi/N)\pm i\sin(\pi/N)\right)^{-1}.
\]
Their Taylor series in a mass error about \(b=z/N\) has radius \(N^{-1}(\sqrt{z^2+\pi^2}+O_M(N^{-1}))\). A mass shift of size \(\alpha_*g_N^2\) is outside this radius, and an error of size \(g_N^3\) with fixed nonzero coefficient is also outside it. The ratio of successive absolute terms of the scalar mass-insertion series is exactly the mass error divided by this radius. This calculation concerns the genuine thermal mode after summing the gauge-free spin denominator and continues to apply to a scalar quasifree terminal mass after fixed blocking.

## The first compact logarithmic coefficient has the same suppression

This strengthens (4) for the signed paired finite part. Denote by \(c_O^0(b)\) and \(c_O^{\rm h}(b)\) the whole ordered compact leading amplitude and its central harmonic term, with the original factor \(g^2\) removed. For one component \(O\) of \(c,s,\tau\) put \(d_O=4,5,5\), respectively. The first compact ordered logarithmic coefficient is
\[
 a_{O,N}(b)=\mathcal F_{O,N}(b)/A_N(b)-c_O^{\rm h}(b)/3
\]
in the notation of [the fixed-period compact expansion][ordered-log]. Uniformly in the small signed interval and \(r=N|b|\ge1\),
\[
 N^{d_O}|a_{O,N}(b)|\le C(1+r)^{d_O-4}e^{-cr}.
 \tag{6}
\]
In particular both the leading compact ordered determinant and its first \(1/\log(4/g^2)\) coefficient obey (5), with different constants. This bounds two exact coefficient functions in the moving mass window. The ordered expansion itself has no simultaneous remainder estimate here.

To prove (6), use the density \(W_N(\vartheta)\) and finite part in equations (2)–(3) of [the flat-holonomy calculation][holonomy]. Write \(H_N=P_N(\vartheta,b)/P_N(0,b)\), and let \(K_O(\vartheta,b)\) be the Wick amplitude in (4) at this twist, without a separate harmonic addition. Then the paired integrand before multiplication by the gauge density is \(H_N(K_O-c_O^0)\). The bound \(W_N\le C|\vartheta|^{-4}\) is independent of the fermion mass. The same exact temporal products give \(|H_N|\le C\) and \(|H_N-1|\le C|\vartheta|(1+|\log|\vartheta||)\) near the center, uniformly for the present \(b\). Indeed the absolute spatial Fourier coefficient bound \(C(1+|\ell|)^{-4}\) for \(\log B+E_f\) uses local derivative bounds \(|\partial_k^j E_f|\le C_j(|b|+|k|)^{1-j}\), \(j\ge1\), which are uniform throughout a fixed sufficiently small mass interval. The selected Fourier indices \(N\ell\) give the stated central modulus after splitting the sum at \(|\ell|=|\vartheta|^{-1}\). The positive lower bound on each fermion winding factor for \(r\ge1\), and the summable winding tails, give the same bounds for the winding factor products.

Let \(K_O(0,\omega,b)\) be the directional central limit for \(\vartheta=\rho\omega\). Its spherical mean is exactly \(c_O^0\), by the angular second moment of the charged exceptional clover symbol, including the full harmonic addition. This directional fact depends only on the gauge symbol and the ordinary central antiperiodic fermion covariance and holds at every mass considered here. The estimates leading to (4) give, with \(B_O=(1+r)^{d_O-4}e^{-cr}\),
\[
 N^{d_O}|K_O(\rho\omega,b)-K_O(0,\omega,b)|\le C B_O\rho
\]
uniformly for small \(\rho\). For the fermion line, differentiation in any flat angle costs at most a constant since \(|\partial_{\vartheta_s}E_f|\le C/N\) and \(1/(N(|b|+|k|))\le1\). The differentiated line retains the exponential bound, including for its central time difference. For the gauge line the low-mode factors described above are smooth in \(\rho\) after canceling the leading radial powers at fixed direction, with bounded first derivative; the other modes obey the summable bounds of (4) after one angle derivative. Together these estimates give the displayed directional modulus, keeping the exact charged clover and fermion pairing.

Since \(\rho^4W_N(\rho\omega)=1+O(\rho(1+|\log\rho|))\), the angularly integrated leading term cancels and the remaining scaled integrand is at most \(CB_O\rho(1+|\log\rho|)\) against \(d\rho/\rho\). Outside the small center ball, (4) and the bounded Pfaffian ratio suffice. The harmonic term itself satisfies the same bound (4). This proves (6), including the whole noncentral flat contribution without replacing its signed paired integral by a probability measure.

The accompanying `verify_shifted_ward_obstruction.py` independently checks the four exact Wilson modes, their shifted eigenvalues, and the three commutator chords and complete clover. Its temporal transfer comparison checks both signs of the mass against direct twisted Fourier sums.

[thermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b74549346ffb0ab49cb829d180e1a5911ed7796f/n1/research/stage45_20261128/thermal_schur_mass.md
[conditional]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/194
[holonomy]: flat_holonomy_finite_part.md
[ordered-log]: fixed_period_compact_ward_log.md
