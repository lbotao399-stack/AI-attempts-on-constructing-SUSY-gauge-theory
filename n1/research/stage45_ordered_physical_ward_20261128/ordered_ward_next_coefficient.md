# The next finite-spacing coefficient of the full ordered thermal Ward root

Keep the original Wilson clover, all four spin and three adjoint color components, the full probe \(\chi\), both contractions, the periodic gauge and antiperiodic time-spin conventions, and the central time difference. At fixed period take the weak-coupling reference of [PR 81][ordered] before letting the period grow. The calculation below evaluates that reference with the original \(t=N/3\) separation and \(m=\mu/N^4\). A superscript \((0)\) denotes the leading weak-coupling channel after dividing out its common \(g^2\). In the quotient these factors cancel.

Put \(h=N^{-1}\) and \(\mathcal M_N(\mu)=h^{-4}\mathfrak m_N^{(0)}(\mu h^4)\). The exact complete reference gives
\[
 \mathcal M_N(\mu)=\mu+\beta_\chi+h^2 R_\chi(\mu)+O_M(h^4),
 \qquad |\mu|\le M ,
 \tag{1}
\]
with the same bound after one derivative in \(\mu\). The functions and coefficients below are absolutely convergent explicit sums, and the reference determinant has a positive uniform limit in its canonical \(N^9\) scaling. In particular the ordered reference root has
\[
 m_N^{(0)}
   =-\beta_\chi N^{-4}-R_\chi(-\beta_\chi)N^{-6}+O(N^{-8}).
 \tag{2}
\]
Their numerical values are \(\beta_\chi\simeq768.948026678\) and \(-R_\chi(-\beta_\chi)\simeq-95862.6215882\). The \(N^{-6}\) term includes the spatial Wilson pole, the original clover form factors, the antiperiodic and periodic winding factors, and the exact central difference. Equations (1)–(2) concern the ordered reference. A simultaneous estimate at \(g_N^2=K_0/\log N\) would require a separate comparison to the actual interacting amplitudes on the shifted mass interval.

## Literal finite-period channels

Write \(e_i=\ell_i\langle\chi^E_t\chi(0)\rangle\), with the same spatial sum as for \(c_i\). The exact current identities in the [physical source dictionary][physical] give \(\tau_1=\partial^c e_2,\ \tau_2=\partial^c e_1\) and
\[
 \delta=c_1\partial^c e_1-c_2\partial^c e_2,\qquad
 \frac{P}{Z^2}=(\partial^c c_1)(\partial^c e_2)-(\partial^c c_2)(\partial^c e_1).
 \tag{3}
\]
Here both time shifts and the electric–magnetic mixed terms remain.

For a periodic spatial momentum \(k\) write \(h_i=2\sin(k_i/2)\), \(r_i=\cos(k_i/2)\), \(H=\sum_i h_i^2\), \(W_s=\sum_i(1-\cos k_i)\), and \(S^2=\sum_i\sin^2 k_i\). For \(k\ne0\) define the electric and magnetic form factors
\[
 \mathrm E=(1+H/4)\sum_i r_i^2(H-h_i^2),\qquad
 \mathrm B=\sum_{i<j} r_i^2 r_j^2(h_i^2+h_j^2).
 \tag{4}
\]
Set \(\cosh E_g=1+H/2\), \(b=1+m+W_s\), and \(\cosh E_f=(b^2+1+S^2)/(2b)\). All masses used below have \(b>0\). The scalar part of the time pole is
\[
 A_f=b-\cosh E_f=\frac{b^2-1-S^2}{2b}.
 \tag{5}
\]
Use the time kernels, at \(2\le t\le N-2\),
\[
\begin{aligned}
 G(t,k)&=\frac{e^{-E_g t}+e^{-E_g(N-t)}}{2\sinh E_g(1-e^{-NE_g})},
 &D(t,k)&=\frac{-e^{-E_g t}+e^{-E_g(N-t)}}{2(1-e^{-NE_g})},\\
 F(t,k)&=\frac{e^{-E_f t}-e^{-E_f(N-t)}}{2b\sinh E_f(1+e^{-NE_f})},
 &V(t,k)&=\frac{e^{-E_f t}+e^{-E_f(N-t)}}{2b(1+e^{-NE_f})}.
\end{aligned}
\tag{6}
\]
Here \(D=\partial_t^c G\). The free inverse at momentum \(-k\) in space is \(A_f F+\gamma_0 V+i\sum_i\gamma_i\sin k_i F\), by the usual scalar denominator \(2b(\cosh E_f-\cos p_0)\) and the separated time shifts. At \(k=0\) the kernels \(F,V\) have their continuous limiting values in \(E_f\), and \(G,D\) are replaced by the explicit zero-spatial-momentum field-strength contribution below.

For clarity, the linear clover plane at a four-momentum \(p\) is \(i\cos(p_\alpha/2)\cos(p_\beta/2)(\widehat p_\alpha A_\beta-\widehat p_\beta A_\alpha)\). This follows by averaging the four adjacent Wilson plaquettes in the original normalization. Contracting against the free gauge covariance gives diagonal electric trace \(-\mathrm E G\) and diagonal magnetic trace \(\mathrm B G\) at nonzero \(k\). For the electric factors, the temporal numerator is \(\cos^2(p_0/2)(\widehat p_0^2\delta_{ij}+h_i h_j)\). Dividing by the scalar gauge denominator removes only the Fourier terms supported at time separation zero or one and leaves the \((1+H/4)(-H\delta_{ij}+h_i h_j)\) electric factor at the stated separations. The electric–magnetic factors contain \(\sin p_0/(\widehat p_0^2+H)\) and yield \(D\) after multiplying the spatial Clifford terms. The spin trace on two plane matrices is zero between unequal planes for the scalar part. The \(\gamma_0\) trace gives opposite signs for two electric and two magnetic matrices. For an electric index \(i\), magnetic \(jk\), and the fermion spatial index \(\ell\), the remaining mixed trace is \(4(\delta_{ij}\delta_{\ell k}-\delta_{ik}\delta_{\ell j})\) for either plane order. Its contraction gives \(-\mathrm B DF\) per mixed plane order. The spin trace and color factor are \(4\) and \(3\).

At spatial momentum zero the ordinary linear clover kernel gives \(-1/N\) per electric direction and color at separated times, since \(N^{-1}\sum_{p_0\ne0}e^{ip_0t}\cos^2(p_0/2)=-1/N\). The constant four-momentum gauge mode is omitted in that Fourier sum. The actual compact ordered coefficient of [PR 81, equation (4)][ordered] retains the additional \(\delta_{AB}/N\) color-summed covariance of the central flat holonomy saddle. Here \(A,B\) are plane indices and the additional term is at zero spatial momentum for every time separation. The full separated zero-spatial-momentum covariance is therefore \(-2/N\) per electric plane and \(+1/N\) per magnetic plane after the color sum. Its mixed entries vanish. This changes the individual electric and full scalar channels and is needed for the next coefficient. With the common factor \(12\) written outside the mode sums, the full four channels are
\[
\begin{aligned}
 c_1^{(0)}
 &=12h^3\left[-h(A_f F)_0+
          \sum_{k\ne0} A_f(\mathrm B-\mathrm E)FG\right],\\
 e_1^{(0)}
 &=12h^3\left[-2h(A_f F)_0-
          \sum_{k\ne0} A_f\mathrm E FG\right],\\
 c_2^{(0)}
 &=12h^3\left[3h V_0+
          \sum_{k\ne0}\big((\mathrm E+\mathrm B)GV-2\mathrm B DF\big)\right],\\
 e_2^{(0)}
 &=12h^3\left[2h V_0+
          \sum_{k\ne0}\big(\mathrm E GV-\mathrm B DF\big)\right].
\end{aligned}
\tag{7}
\]
The subscript \(0\) in (7) is the spatial momentum. The full vector channel keeps the factor \(18\) in its leading scaled zero-mode value. The electric vector channel instead has \(12\).

## A convergent expression for the next coefficient

Use \(s=t/N\), \(x=Nk\), \(q=|x|\), \(Q=q^2\), \(Q_4=\sum_i x_i^4\) and \(Q_6=\sum_i x_i^6\). The nonzero mode sums in this section run over \(x\in2\pi\mathbb Z^3\setminus\{0\}\). Define
\[
 \omega=(Q^2+Q_4)/8,\qquad
 \eta=-Q_6/48-QQ_4/12-Q^3/16,\qquad
 \epsilon_g=-(Q^2+Q_4)/(24q).
\]
At \(m=\mu h^4\) the Wilson and clover expansions are
\[
\begin{aligned}
 h^{-4}A_f&=\mu+\omega+h^2\eta+O_M(h^4(1+q)^8),\\
 h^{-1}E_g&=q+h^2\epsilon_g+O(h^4(1+q)^5),&
 h^{-1}E_f&=q+4h^2\epsilon_g+O_M(h^4(1+q)^5),\\
 h^{-2}\mathrm E&=2Q+h^2(Q^2/4+Q_4/12)+O(h^4(1+q)^6),\\
 h^{-2}\mathrm B&=2Q+h^2(-Q^2/4-5Q_4/12)+O(h^4(1+q)^6).
\end{aligned}
\tag{8}
\]
For example,
\[
 b^2-1-S^2=2m+\sum_i(1-\cos k_i)^2+(m+W_s)^2
\]
gives the first line of (8), including cancellation of the coefficient linear in \(\mu h^2\). The dispersion terms follow by expanding the cosh identities in (5)–(6).

Define four leading thermal functions by \(u=e^{-qs},\ v=e^{-q(1-s)},\ w_0=e^{-q}\) and
\[
 G_*=\frac{u+v}{2q(1-w_0)},\qquad
 F_*=\frac{u-v}{2q(1+w_0)},\qquad
 V_*=\frac{u+v}{2(1+w_0)},\qquad
 D_*=\frac{-u+v}{2(1-w_0)}.
\]
The expansion of each scaled time kernel, with square-order coefficients displayed in the same order, is
\[
\begin{array}{c|cc}
 &\text{order }h^0&\text{order }h^2\\ \hline
 hG&G_*&\epsilon_g\partial_qG_*-(Q/6)G_*\\
 hF&F_*&4\epsilon_g\partial_qF_*-(2Q/3)F_*\\
 V&V_*&4\epsilon_g\partial_qV_*-(Q/2)V_*\\
 D&D_*&\epsilon_g\partial_qD_*
\end{array}
\tag{9}
\]
These follow directly from (6), accounting for the factor \(E/\sinh E\) in the two scaled scalar time kernels and the extra \(1/b\) in both fermion kernels.

The explicit series for \(R_\chi\) can be given without suppressing any order-\(h^2\) product. Treat \(z\) below as a formal variable with \(z^2=0\). In the following expressions replace \(A=\mu+\omega+z\eta\), \(E=2Q+z(Q^2/4+Q_4/12)\), \(B=2Q+z(-Q^2/4-5Q_4/12)\), and \((G,F,V,D)\) by their two-column values in (9) with \(h^2\) replaced by \(z\). Form the four series
\[
\begin{aligned}
 C_1&=-3\mu(1-2s)+12\sum A(B-E)FG,&
 E_1&=-6\mu(1-2s)-12\sum AE FG,\\
 C_2&=18+12\sum[(E+B)GV-2BDF],&
 E_2&=12+12\sum[E GV-BDF].
\end{aligned}
\tag{10}
\]
They are the two expansion coefficients of \(h^{-7}(c_1^{(0)},e_1^{(0)})\) and \(h^{-4}(c_2^{(0)},e_2^{(0)})\). The constant spatial mode contributes no coefficient of \(z\). This is immediate from \(E_f(0)=|\log(1+m)|\), \(V_0=\cosh(E_f(N/2-t))/(2b\cosh(NE_f/2))\), and \(F_0=\sinh(E_f(N/2-t))/(2b\sinh E_f\cosh(NE_f/2))\), each interpreted by its even analytic extension in \(E_f\).

On these series put \(\mathcal D=\partial_s+(z/6)\partial_s^3\) and at \(s=1/3\) form
\[
 \mathcal P=(\mathcal D C_1)(\mathcal D E_2)-(\mathcal D C_2)(\mathcal D E_1),
 \qquad
 \mathcal Q=-C_2\mathcal D E_2 .
 \tag{11}
\]
The term \(z\partial_s^3/6\) is from the prescribed central difference. The omitted product \(C_1\mathcal D E_1\) in \(\mathcal Q\) has a factor \(h^6\) in the actual normalized determinant (3). Write \(\mathcal P=P_0+zP_2,\ \mathcal Q=Q_0+zQ_2\); these subscripts now denote the displayed series coefficients. Then
\[
 R_\chi(\mu)=\frac{P_2}{Q_0}-\frac{P_0 Q_2}{Q_0^2}.
 \tag{12}
\]

## Leading response, positivity and uniform error

Let \(w(q,s)=q(u^2+v^2)/(2(1-w_0^2))\). The zeroth-order terms of (10) give
\[
\begin{aligned}
 (C_2)_0&=18+48\sum w,&(\partial_s E_2)_0&=24\sum\partial_s w,\\
 (\partial_s C_2)_0&=48\sum\partial_s w,&
 (\partial_s C_1)_0&=6\mu,\\
 (\partial_s E_1)_0&=\mu(12+24\sum w)+24\sum\omega w .
\end{aligned}
\]
In particular \(Q_0=-(18+48\sum w)\,24\sum\partial_s w>0\) at \(s=1/3\), since each \(\partial_s w<0\). This is the full ordered determinant, including the mixed terms and zero-spatial-momentum channel. Algebra gives \(P_0/Q_0=\mu+\beta_\chi\), where
\[
 \beta_\chi=\frac{48\sum\omega w}{18+48\sum w}>0 .
\tag{13}
\]

Here are error bounds that justify expansion of the infinite sums and differences. Fix a compact interval in \(0<s<1\) containing \(1/3\) in its interior and a bound \(|\mu|\le M\). On \(0<|k|\le\varepsilon\), with \(\varepsilon\) fixed sufficiently small, Taylor remainders in (8) are bounded by their displayed polynomials, also after one \(\mu\)-derivative. The dependence of the energy on \(\mu\) follows from \(\partial_m\cosh E_f=A_f/b\), hence \(\partial_\mu(h^{-1}E_f)=h^3 A_f/(b\sinh E_f)=O_M(h^6(1+q)^3)\) there. Both \(h^{-1}E_f\) and \(h^{-1}E_g\) stay comparable to \(q\), uniformly for these modes as \(N\) grows. Since \(q\ge2\pi\), the winding denominators and their derivatives are bounded. Every kernel derivative in a fixed finite order with respect to \(s\) and to the rescaled energy is bounded by a fixed polynomial in \(q\) times \(e^{-c q}\) throughout the intervening Taylor intervals. This proves modewise errors \(O_M(h^4(1+q)^d e^{-c q})\) in (9) and (10), also for one \(\mu\)-derivative and up to five \(s\)-derivatives. The coefficients (8)–(9) themselves have the same exponential weight after insertion in (10). On the remaining Brillouin modes, the boson and fermion energies have a fixed positive lower bound, including near Wilson doublers. For the fermion this follows because \(E_f=0\) would require \(b=1\) and \(S^2=0\), which first occur at \(k=0,m=0\) in the admitted small-mass neighborhood. Their time kernels contribute at most a polynomial in \(N\) times \(e^{-c_\varepsilon N}\), even with the indicated derivatives. The tail of the infinite coefficient series beyond the low region has the same form. The separately evaluated spatial zero mode has \(O_M(h^4)\) scaled errors by the even hyperbolic expressions above.

Taylor expanding each central difference in \(s\) supplies \(\mathcal D+O_M(h^4)\) by the uniform fifth derivative. Thus the exact rescaled numerator and denominator in (3) are \(P_0+h^2P_2+O_M(h^4)\) and \(Q_0+h^2Q_2+O_M(h^4)\), with the same bounds after one \(\mu\)-derivative. The positive \(Q_0\) proves (1), including the determinant margin and the derivative \(1+O_M(h^2)\) in the scaled mass. On any window \(|\mu|\le M>\beta_\chi\), the ordered reference has the unique simple root for large \(N\). Applying (1) at \(-\beta_\chi-h^2R_\chi(-\beta_\chi)\) and using the uniform slope gives (2).

## Rounding and tail certificate

The interval certificate encloses the three constants by
\[
 768.948026675<\beta_\chi<768.948026682,\qquad
 -95862.621590<-R_\chi(-\beta_\chi)<-95862.621586,
 \qquad 7686.11345025<Q_0<7686.11345032 .
\]
For each order-zero or order-two channel jet in (10) through three \(s\)-derivatives at \(s=1/3\), and for \(|\mu|\le1000\), an omitted one-mode term has magnitude at most \(10^6 q^{16} e^{-2q/3}\). Indeed \(q>6\), so \(|\mu+\omega|\le2q^4\), \(|\eta|\le q^6/6\), \(|\epsilon_g|\le q^3/12\), and the two order-two clover multipliers are at most \(q^4\). The four leading kernels at derivative order \(n\le3\) are bounded by \(2q^n e^{-q/3}\). Their \(q\)-derivatives are bounded by \(5q^n e^{-q/3}\) from the displayed winding fractions. The order-two kernel jets are then bounded by \(5q^{n+3}e^{-q/3}\). Leibniz's formula and (10) give the stated conservative bound.

For the cubic cutoff \(\max_i|x_i|/(2\pi)\le36\), shell \(n\ge37\) has at most \(26n^2\) terms, with \(6n<q<12n\) and \(e^{4}>50\). Thus the remaining jet error is at most the geometric majorant with first term \(26\cdot10^6\cdot12^{16}\cdot37^{18}/50^{37}\) and successive ratio bounded by \((38/37)^{18}/50\). It is below \(1.154\cdot10^{-10}\) per jet. The finite terms are evaluated with interval arithmetic, with multiplicities from coordinate permutations and sign choices and a separate radius for the omitted jets. The interval for \(\beta_\chi\) is substituted into (12) before evaluating the second root coefficient.

## Replay

Run `OPENBLAS_NUM_THREADS=1 python3 -I -B verify_ordered_ward_next.py`. It compares the exact scalar formulas with independently evaluated temporal gauge and gluino Fourier sums, the exact compact harmonic covariance, and four-component Clifford contractions on complete periodic spatial grids at \(N=12,15\). It then evaluates the convergent coefficient sums and checks the next coefficient through the exact finite-period quotient at \(N=36,48,72,96\). The interval enclosure is reproduced by `python3 -I -B certify_ordered_ward_numbers.py` with mpmath. The convergence, determinant sign, and remainder bounds follow from the analytic estimates.

[ordered]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md
[physical]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md
