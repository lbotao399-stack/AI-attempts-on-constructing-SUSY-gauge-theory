# The explicit flat-holonomy finite part and its continuum Ward cancellation

Keep the original compact \(SU(2)\) Wilson theory and complete thermal Ward sources at \(t=N/3\). This note evaluates the finite-part representation in the [fixed-period logarithmic calculation][log]. The limits remain ordered. At each fixed \(N\) expand the actual compact Ward ratio as
\[
 \mathfrak m_N(m,g)=\mathfrak m_N^{(0)}(m)+
       \frac{\ell_N(m)}{\log(4/g^2)}
       +o_N\!\left(1/\log(4/g^2)\right)
\]
on a mass interval where the ordered denominator is positive. Then for every fixed \(M\) there is \(C_M\) such that at all sufficiently large compatible periods,
\[
 \sup_{|z|\le M} N\,|\ell_N(z/N)|
       \le C_M N^{-2}.
 \tag{1}
\]
The entire finite-part contribution is included. In particular the first logarithmic correction cancels in the continuum ordered Ward ratio. This result uses no uniform remainder in \(g\) and makes no simultaneous \(g_N^2=K_0/\log N\) assertion.

## The flat density in four holonomy angles

Write a constant diagonal flat representative as
\[
 U_{x,\mu}=\exp(i\theta_\mu\sigma_3/(2N)),\qquad
 p_{q,\theta}=(2\pi q+\theta)/N,\quad
 \widehat p^{\,2}=\sum_\mu4\sin^2(p_\mu/2).
\]
The angle cube \(\mathbb T^4=[-\pi,\pi)^4\) suffices for the adjoint theory. The other central copies are related by exact center flips. Weyl conjugation sends \(\theta\) to \(-\theta\). Both copies and the finite gauge-orbit normalization cancel from the normalized finite part. A noncentral \(\theta\) has at least one \(\theta_\mu\ne0\) in this cube.

One can compute the Laplace density before maximal-tree gauge fixing. The full flat tangent space splits orthogonally into the gauge orbit \(\mathcal G/U(1)\) and the four neutral constant link-angle directions. The latter have a flat metric independent of \(\theta\) because each holonomy derivative is the same neutral angle at every site, divided by \(N\). The orbit Jacobian is \(\det{}'(d_{0,\theta}^\dagger d_{0,\theta})^{1/2}\). This follows by differentiating the product site action on links and using their Haar metric. The stabilizer \(U(1)\) is the constant Cartan subgroup, whose quotient volume is independent of \(\theta\). At a flat link field the normal Hessian of the Wilson action \(S\) is \(d_{1,\theta}^\dagger d_{1,\theta}/4\). Site translation diagonalizes these two operators in the constant diagonal frame.

For the charged color pair, regard the two real components as one complex field. At every charged momentum its gauge-orbit determinant contributes \((\widehat p^{\,2})^{+1}\). Its three complex transverse links give the Gaussian normal factor \((\widehat p^{\,2})^{-3}\). A real neutral momentum gives the corresponding powers \(+1/2\) and \(-3/2\); the neutral zero mode consists of a stabilizer and holonomy tangents. The entire neutral factor is independent of \(\theta\). Thus, with the orbit integrated and fixed constants absorbed, the flat measure is proportional to
\[
 W_N(\theta)\,d^4\theta,\qquad
 W_N(\theta)=N^{-4}
   \frac{\prod_{q\ne0}(\widehat p_{q,0}^{\,2})^{2}}
        {\prod_q(\widehat p_{q,\theta}^{\,2})^{2}} .
 \tag{2}
\]
Here \(q\) runs over the full periodic momentum set. This full-link derivation agrees with the tree-gauge density by the exact tree Haar change of variables for gauge-invariant integrands. The constant in (2) is chosen so that \(|\theta|^4W_N(\theta)\to1\) at the center.

Let \(P_N(\theta,m)=p_m(U(\theta))\). Let \(B_O(\theta,m)\) be the unnormalized normal-Gaussian insertion from equation (2) of [the logarithmic calculation][log]. The effect of the noncentral flat term in its first logarithmic coefficient is exactly
\[
 \frac{\mathcal F_{O,N}(m)}{A_N(m)}
 =\frac4{|S^3|}
 \lim_{\epsilon\downarrow0}
 \int_{|\theta|>\epsilon}
 W_N(\theta)\left[
 \frac{B_O(\theta,m)}{P_N(0,m)}
      -c_O^0(m)\frac{P_N(\theta,m)}{P_N(0,m)}
 \right]d^4\theta .
 \tag{3}
\]
Indeed (2) has radial leading density \(dr/r\) times surface measure. In the compact central calculation the cutoff scale is \((4/g^2)^{-1/4}\), from the exact quartic toron action. Thus the coefficient of \(\log(4/g^2)\) in the vacuum is one fourth of the full spherical coefficient in the flat \(dr/r\) measure. This also follows by comparing the angular normal Laplace factors on the punctured rank-one cone. The central quaternion radius and \(|\theta|/(2N)\) agree up to relative \(O_N(|\theta|^2)\) near the center, so changing between these paired cutoffs does not change (3).

## Complete Gaussian source formula at every flat twist

For each charge \(\kappa\in\{0,+1,-1\}\), use the respective adjoint color projection \(\Pi_\kappa\). Twisted momenta for the gauge field are \(p_{q,\kappa\theta}\). The linear clover symbol for plane \(A=(\mu,\nu)\), in midpoint coordinates, is
\[
 L_A(p)A'=i\cos(p_\mu/2)\cos(p_\nu/2)
           (\widehat p_\mu A'_\nu-\widehat p_\nu A'_\mu).
\]
After dividing out \(g^2\), the gauge curvature covariance is the Fourier sum of \(L_A(p)L_B(p)^*/\widehat p^{\,2}\), with the charge projections and the factor \(1/N^4\). The neutral four-momentum zero is omitted. Transverse projection can be suppressed here because the clover symbol annihilates the twisted gradient. This covariance is exactly the Hessian contraction at the flat saddle. A locally flat gauge removes the background links at the cost of the stated boundary twists, so the symbol is the ordinary shifted clover symbol.

For the Majorana field put
\[
 p_{\kappa,q}^{\rm F}=(2\pi q+\pi e_0+\kappa\theta)/N,\quad
 U(p)=\sum_\mu(1-\cos p_\mu),\quad
 \Delta_m(p)=(m+U(p))^2+\sum_\mu\sin^2p_\mu .
\]
The correctly oriented flat Pfaffian is
\[
 P_N(\theta,m)=\prod_{\kappa,q}\Delta_m(p_{\kappa,q}^{\rm F}) .
 \tag{4}
\]
The squared equality follows from the four-spin Dirac determinant of each Fourier mode. The polynomial sign is fixed by large positive \(m\), which proves (4) throughout the real interval. For nonsingular twists the unnormalized fermionic pair is \(P_N D_W^{-1}C^{-1}\). For all twists, including exact kernel strata, use the Fourier sum of
\[
 \Pi_\kappa\left[m+U(p_{\kappa,q}^{\rm F})
                 -i\sum_\mu\gamma_\mu\sin(p_{\kappa,q,\mu}^{\rm F})\right] C^{-1}
   \prod_{(\kappa',q')\ne(\kappa,q)}
                \Delta_m(p_{\kappa',q'}^{\rm F})
 \tag{5}
\]
with the usual \(1/N^4\) and endpoint phases. This is the complemented product before any inverse. It agrees with the complete Pfaffian pair minor on the nonsingular set and hence everywhere by polynomial continuity in \(m\) and continuity in \(\theta\).

Contract the two plane spin matrices in \(O\) with the gauge covariance and (5), and sum all the original spatial sink sites and charge and spin coordinates. This gives \(B_O(\theta,m)\). No derivative of a Pfaffian pair minor enters \(B_O\) because both clovers vanish at every flat link field. These formulas also cover each central time difference in the original order.

## Uniform bounds on the two products of eigenvalues

Set \(h=1/N\), \(|z|\le M\), and \(m=zh\). The bounds used below are
\[
 W_N(\theta)\le C|\theta|^{-4},\qquad
 \left||\theta|^4W_N(\theta)-1\right|\le C r(1+|\log r|),
 \qquad \frac{P_N(\theta,m)}{P_N(0,m)}\le C_M,
 \tag{6}
\]
where \(r=|\theta|\), the middle assertion concerns small \(r\), and the Pfaffian ratio has the same central modulus about \(1\). The following explicit time products prove the bounds. For \(b=1+m+\sum_i(1-\cos k_i)>0\), write
\[
 \cosh E_g=1+\tfrac12\sum_i\widehat k_i^2,\qquad
 \cosh E_f=\frac{b^2+1+\sum_i\sin^2k_i}{2b}.
\]
At fixed spatial momentum the charged gauge temporal product and the fermion temporal product are respectively
\[
 e^{NE_g}\left(1-2\cos\theta_0\,e^{-NE_g}+e^{-2NE_g}\right),
 \qquad
 b^N e^{NE_f}\left(1+2\cos\theta_0\,e^{-NE_f}+e^{-2NE_f}\right).
 \tag{7}
\]
They follow by factoring the trigonometric polynomial in the roots of the twisted temporal boundary condition. For the neutral gauge spatial zero mode, the product excluding temporal zero is \(N^2\).

For completeness the ratio of the vacuum factors in (7) is uniformly bounded, including its central modulus. In three spatial dimensions the Fourier coefficients of \(E_g\) and \(\log b+E_f\), at nonzero Fourier index \(\ell\), have bound \(C_M(1+|\ell|)^{-4}\), uniformly for the given masses. Away from the spatial origin these functions are smooth with uniform derivatives. For \(E_f\) near zero use
\[
 E_f=2\operatorname{arsinh}\frac{\sqrt{(b-1)^2+\sum_i\sin^2 k_i}}{2\sqrt b}.
\]
The radicand is comparable to \(|k|^2+m^2\), and its derivatives of order \(j\ge1\) are bounded by \(C_j(|k|+|m|)^{2-j}\) in a fixed neighborhood. The composed energy has derivative bounds \(C_j|k|^{1-j}\) for \(j\ge1\), and \(E_f(k)-E_f(0)=O(|k|)\). The corresponding bounds for \(E_g\) follow from its analogous scalar formula. On a dyadic annulus of radius \(u\) the Fourier coefficient, after subtracting the constant value at zero, is bounded by \(C u^4\min(1,(|\ell|u)^{-5})\), by five integrations by parts on the annular cutoff. Summing these bounds proves the stated decay. The shifted spatial sum in the exponent of (7) selects Fourier indices \(N\ell\). Its difference from the zero-shift sum, including the factor \(N\), is therefore bounded by
\(\sum_{\ell\ne0}C|\ell|^{-4}|e^{i\ell\cdot\theta_s}-1|\).
Its global bound and its \(O(r(1+|\log r|))\) central modulus follow by splitting the series at \(|\ell|=r^{-1}\).

The winding factors for nonzero integer spatial modes have an absolutely summable exponential variation, because \(NE_g,NE_f\ge c|2\pi n+\kappa\theta_s|\) there. Their values are bounded below away from zero. For the low gauge mode, its factor in (7) is comparable to \(r^2\) globally on the chosen angle cube and equals \(r^2(1+O(r))\) near zero, uniformly in \(N\). Use \(NE_g(\theta_s/N)=|\theta_s|+O(N^{-2}|\theta_s|^3)\) and \(2e^{-NE_g}(\cosh NE_g-\cos\theta_0)\). The central denominator \(N^2\) from the neutral spatial zero product cancels the explicit \(N^{-4}\) in (2) after squaring. This proves the gauge assertions in (6). For fermions the low winding factors are bounded above everywhere and below near the central angle, where they have the same central modulus. The central antiperiodic winding factors are at least one. These observations and the vacuum-factor bound prove the Pfaffian assertion. They also give a uniform bound on the Pfaffian ratio after removing **one** specified fermion temporal winding factor. The removed-factor expression means its complementary product even when that factor is zero.

## Modewise continuum Ward identity and uniform comparison

Use the original two traces of the spatially summed spinor correlations. For a source \(O=c_i\) scale \(B_O/P_N(0,m)\) by \(N^4\), and for \(O=s_i,\tau_i\) by \(N^5\). Denote the resulting three two-vectors at twist \(\theta\) by \(C_N(\theta,z),S_N(\theta,z),T_N(\theta,z)\). They are uniformly bounded for \(|z|\le M\) and for every noncentral angle. Along a ray \(\theta=r\omega\) they have directional limits and a uniform modulus \(C_M r(1+|\log r|)\). Below, a superscript \(0\) on a channel vector denotes its compact ordered central value. The spherical mean of each directional limit is that ordered value. In addition, with
\[
 z_{\rm p}=N\log(1+z/N),
\]
we have the uniform residual
\[
 \sup_{\theta\ne0,\,|z|\le M}
       |S_N(\theta,z)+z_{\rm p} C_N(\theta,z)|\le C_M h^2 .
 \tag{8}
\]
Here the same complete current \(S_0\) and canonical central difference are used.

Details of the two regularity assertions and of (8) are as follows. At a separated time, the twisted temporal inverse of \(2(\cosh E-\cos p_0)\) has the closed form
\[
 P_{E,\omega}(t)=
 \frac{e^{-Et}/(1-\omega^{-1}e^{-NE})
           +\omega e^{-E(N-t)}/(1-\omega e^{-NE})}{2\sinh E}.
 \tag{9}
\]
The boundary value is \(\omega=e^{i\theta_0}\) in a charge-\(+1\) gauge sector, and the fermion value is its charged or neutral phase with the extra antiperiodic minus sign. The fermion inverse has the factor \(1/b\) and the usual scalar, vector and time-difference numerator. If its winding factor \(f=|1-\omega e^{-NE}|^2\) vanishes, work instead with
\[
 f P_{E,\omega}(t)
   =e^{-NE}\frac{\sinh(E(N-t))+\omega\sinh(Et)}{\sinh E}.
 \tag{10}
\]
The limit at \(E=0\) is regular. Equation (10) times the complementary factor in (7) is the Pfaffian-minor expression (5) summed in time. This clears the only potentially singular temporal denominator in the estimates.

For nonzero spatial integer modes the gauge clovers, the fermion propagator times its removed factor, and their fixed scaled time derivatives are exponentially small with a polynomial in \(|2\pi n+\kappa\theta_s|\), uniformly at separated \(s=t/N\) in a fixed neighborhood of \(1/3\). Polynomial contact pieces in the electric contraction vanish at these times. The finite Brillouin modes outside a small fixed ball in the actual lattice momentum have a uniform positive lattice energy and an exponentially small \(N\)-tail. The exceptional charged low gauge mode, with spatial momentum \(\theta_s/N\) and temporal twist \(\theta_0\), is bounded after the factor \(N\) of its spatial covariance is taken. To see this, put \(y=NE_g\). In (9) the denominator after multiplying out the exponential winding is proportional to \(\cosh y-\cos\theta_0\), which is \(r^2\) times a smooth positive factor along every ray, with uniform value and derivative bounds. Each diagonal electric or magnetic numerator contains two spatial shifted momentum factors. The mixed electric and magnetic numerator contains one spatial factor and the temporal central derivative, whose remaining numerator is \(-\cosh(y(1-s))+\omega\cosh(ys)=O(r)\). Thus the apparent \(r^{-2}\) cancels at the level of the whole clover. Its scaled temporal derivatives have the same directional bounds. The fermion at this central angle has a uniform scaled antiperiodic gap. Combining the resulting \(O(r)\) radial kernel error with (6) gives the stated uniform paired modulus. The directional limit is obtained directly from the single charged four-momentum that tends to zero, plus the ordinary central nonzero modes. Its clover tensor is the two-form covariance of wedging with the direction \(\omega\). The spherical average is \(1/2\) per plane and charged color, giving exactly the ordered harmonic addition of PR 81. This identifies the spherical means without an absolute separation of the divergent terms.

In the continuum reference at any twist the local divergence of the original free current has the identity
\[
 \partial_\mu S_\mu+z_{\rm p}\chi
   = \gamma(F)(\gamma_\mu D_\mu+z_{\rm p})\lambda
       +\gamma(D_\mu F)\gamma_\mu\lambda .
\]
Clifford expansion and \(D_{[\mu}F_{\rho\sigma]}=0\) reduce the last term to a gamma contraction of \(D_\rho F_{\rho\sigma}\). In its two-clover correlation this gauge equation gives a derivative of the twisted delta function at the other source. The fermion equation in the first term gives the analogous delta contact. At the separated times both vanish. These statements hold for each pair of opposite spatial modes before summing them, because the contact is temporal at each spatial momentum and their spatial total momentum is zero. The zero-momentum harmonic curvature is constant and has identically zero gauge derivative. At a fermion kernel the same statement holds after multiplying by the cleared winding factor, by (10) or continuity of the resulting pair numerator. Thus multiplying a paired continuum mode by a \(\theta\), mass or momentum-dependent scalar does not spoil the separated identity.

To compare with the lattice at the same phases, use \(x=Nk\) and the same small-momentum expansions as in the [ordered physical window][window]. The lattice gauge energy in scaled coordinates differs from \(|x|\) by \(O(h^2|x|^3)\), and the clover multipliers and central time difference have only even first errors in \(h\). The lattice fermion scalar numerator divided by \(h\) is \(z_{\rm p}+O_M(h^2(1+|x|)^4)\), and its scaled energy is \(\sqrt{|x|^2+z_{\rm p}^2}+O_M(h^2(1+|x|)^4)\). At a low exceptional spatial mode these estimates are uniform even when \(z=x=0\): the error in the squared energy is \(O_M(h^2(|x|^2+z^2)^2)\), by expanding the displayed cosh identity, and both energies are comparable to \(\sqrt{|x|^2+z^2}\). The extra lattice \(1/b\) is \(1-zh+O_M(h^2(1+|x|)^2)\). In (10) these yield a uniform kernel comparison after the winding denominator is cleared. For the central low gauge mode divide its diagonal numerators and denominator by \(r^2\), or its mixed numerator by \(r^2\) using the temporal derivative just described. The same \(O(h^2)\) comparison holds there because the denominator has a uniform positive reduced lower bound and the leading dispersion errors contain the same powers of \(r\). The high modes satisfy summable polynomial-exponential remainders. The central difference in scaled time costs \(O(h^2)\) by the third derivative bound. Therefore every lattice mode is its continuum counterpart, multiplied by \(1-zh\) and its bounded complementary Pfaffian weight, with a summable \(O_M(h^2)\) error. The modewise continuum identity proves (8) without a lower bound on a background Pfaffian or transfer denominator.

The central comparison has one extra radial derivative at the same order. Work on a small fixed central ball, where the fermion has a scaled antiperiodic gap and its normal pair can be normalized within that background. For the low gauge mode write the denominator in (9) as \(r^2D(h,r,\omega)\) with \(D\) smooth and uniformly positive at \(r=0\). This follows from the analytic expansion of \((NE_g)^2\) in the small spatial increments and from \(1-\cos(r\omega_0)\). Each diagonal clover numerator has the same explicit \(r^2\). The mixed numerator has one factor \(r\) from the spatial derivative and one from \(-\cosh(y(1-s))+\omega_g\cosh(ys)\), where \(\omega_g=e^{ir\omega_0}\). After dividing these factors, the scaled clover kernels are smooth in \(r,h^2\), with uniform derivatives on the unit directional sphere. Their lattice-continuum difference is \(O(h^2)\) also after one radial derivative. The low fermion kernels in this ball are analytic functions of \((NE_f)^2\) and the temporal phase, since their \(\cosh(NE_f)-\cos\arg\omega_f\) is bounded below. The expansions of \((NE_f)^2\), \(A_f/h\), and \(b^{-1}\) against the continuum value at \(z_{\rm p}\) hold with \(O_M(h^2)\) remainders after this same derivative by ordinary Taylor expansion for bounded \(x\). For higher spatial modes the radial derivative differentiates \(x=2\pi n+\kappa r\omega_s\) and the winding phases. The polynomial-exponential bounds used in (8) hold for the differentiated remainders as well, since these energies are uniformly bounded away from the small-argument regime. This justifies termwise comparison after one radial derivative uniformly on the smaller ball. Applying the continuum Ward identity to the normalized background source, its lattice residual has directional value \(O_M(h^2)\) and a radial error \(O_M(h^2r)\). Multiplying by the vacuum ratio in (6) changes the latter to \(O_M(h^2 r(1+|\log r|))\). This strengthened paired modulus is used only for the Ward residual.

## The paired logarithmic coefficient

Apply (3) to every canonical scaled channel and add the universal centered harmonic term of [the logarithmic calculation][log]. Let \(b_C,b_S,b_T\) be the resulting two-vector coefficients of \(1/\log(4/g^2)\). Equations (6) and the paired radial modulus imply they are uniformly bounded. Indeed for each channel its constant directional subtraction has mean zero, and the remaining radial error \(O(r(1+|\log r|))\) is integrable against \(r^{-4}d^4\theta\). The centered harmonic term is uniformly bounded as well.

For the residual \(S+z_{\rm p}C\), its exterior value and central angular average are \(O_M(h^2)\) by (8). Outside a fixed central ball the integral in (3) is \(O_M(h^2)\). In the central ball the directional residual minus its spherical mean has angular integral zero against the leading \(r^{-4}\) density. Its remaining integrand, after that density is extracted, is \(O_M(h^2 r(1+|\log r|))\). This follows from the strengthened paired modulus and the weight expansion (6), whose error multiplies an \(O_M(h^2)\) residual. It is integrable in \(dr/r\) with \(O_M(h^2)\) norm. The universal harmonic residual is \(O_M(h^2)\) by the constant-curvature continuum identity and the same Wilson pole comparison at central spatial momentum. Consequently
\[
 |b_S+z_{\rm p}b_C|\le C_M h^2 .
 \tag{11}
\]

Finally the scaled Ward ratio is \(-\det(S,T)/\det(C,T)\). At the ordered central value its denominator is bounded below on \(|z|\le M\) by [the physical-window calculation][window]. There \(S^0+z_{\rm p}C^0=O_M(h^2)\). Differentiate the ratio with respect to the logarithmic channel coefficient after rewriting its difference from \(z_{\rm p}\) as \(-\det(S+z_{\rm p}C,T)/\det(C,T)\). The terms contain either \(b_S+z_{\rm p}b_C\) or \(S^0+z_{\rm p}C^0\) times bounded channels and their bounded logarithmic coefficients. Equation (11) and the denominator lower bound give (1). The ordered central harmonic cancellation alone would not suffice for this estimate. The paired noncentral source integral and the signed finite-lattice normalization are both used.

## Replay

Run `OPENBLAS_NUM_THREADS=1 python3 -I -B verify_flat_holonomy_finite_part.py`. The replay compares the explicit charged coarea with the direct covariant gradient and curl matrices, checks the finite temporal products and cleared kernels against Fourier sums, and verifies the full four-spin continuum Ward residual for general charged modes. The uniform estimates above use the analytic comparison.

[log]: fixed_period_compact_ward_log.md
[window]: ordered_ward_physical_window.md
