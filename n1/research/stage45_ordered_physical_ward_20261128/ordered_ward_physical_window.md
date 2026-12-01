# The complete ordered thermal Ward reference on a physical mass window

Use the original four-component, three-color Wilson sources at \(t=N/3\), with \(3\mid N\). Let \(m=z/N\), where \(|z|\le M\) for a fixed \(M\). At fixed \(N\), take the leading weak-coupling reference of [PR 81][ordered]. Retain the complete clovers and the full probe \(\chi\), both spin traces, and the antiperiodic fermion seam. A superscript \((0)\) denotes the leading weak-coupling channel after the common \(g^2\) has been extracted. Let \(h=N^{-1}\) and put
\[
 z_{\rm p}=N\log(1+z/N).
\]
At the physical mass resolution the complete ordered ratio and determinant obey
\[
\begin{split}
 N\mathfrak m_N^{(0)}(z/N)
   &=z_{\rm p}+O_M(N^{-2})
     =z-\frac{z^2}{2N}+O_M(N^{-2}),\\
 N^9\delta_N^{(0)}(z/N)
   &=(1-z/N)^2\,\Delta(z_{\rm p})+O_M(N^{-2}).
\end{split}
\tag{1}
\]
The errors have the same bounds after one derivative in \(z\). The continuum denominator \(\Delta(z)\) has an explicit positive lower bound on the entire interval. The continuum window and its positivity were previously obtained in PR 81. Equation (1) gives its first lattice correction in the original normalization. A simultaneous compact comparison at \(g_N^2=K_0/\log N\) behaves differently on the same **bare** mass window, as shown below.

## Exact continuum cancellation with the full probe

Let \(s=t/N\). In this section \(0<s<1/2\), and time derivatives are ordinary \(s\)-derivatives. Write \(q=|x|\) for nonzero \(x\in2\pi\mathbb Z^3\), and \(\varepsilon=\sqrt{q^2+z^2}\). Introduce the periodic gauge and antiperiodic fermion kernels
\[
 G_q(s)=\frac{\cosh(q(1/2-s))}{2q\sinh(q/2)},\qquad
 F_\varepsilon(s)=\frac{\sinh(\varepsilon(1/2-s))}{2\varepsilon\cosh(\varepsilon/2)},
 \qquad
 V_\varepsilon(s)=-F_\varepsilon'(s).
 \tag{2}
\]
At \(\varepsilon=0\) use the even analytic limits \(F_0=(1-2s)/4\) and \(V_0=1/2\). Define
\[
 a=36F_{|z|},\qquad b=36V_{|z|},\qquad
 H=-24\sum_{x\ne0}q^2(G_q F_\varepsilon)',\qquad
 R=24\sum_{x\ne0}q^2(G_q F_\varepsilon)'' .
 \tag{3}
\]
On this time interval \(a,b,H,R>0\). For the last two, \(G_q,F_\varepsilon>0\), both first derivatives are negative, and \(G_q''=q^2G_q\), \(F_\varepsilon''=\varepsilon^2F_\varepsilon\).

Let \(c_i,e_i\) now denote the continuum limits of the canonically scaled undifferentiated channels, where \(e_i\) keeps the electric sink and full probe. With the two exact finite-period current identities and the [full clover modal formulas][next], the limits are
\[
 c_1=-z a/3,\qquad c_2=b+2H,\qquad e_2=2b/3+H,\qquad
 e_1=-2za/3-24z\sum_{x\ne0}q^2G_q F_\varepsilon .
 \tag{4}
\]
At each nonzero spatial momentum the electric and magnetic scalar traces cancel in \(c_1\). Their vector traces add, and the mixed electric–magnetic terms combine with the vector trace into \(-(G_q F_\varepsilon)'\). At zero spatial momentum the full separated covariance, including the compact central holonomy saddle of PR 81, is \(-2/N\) per electric plane and \(+1/N\) per magnetic plane after the color sum. These values give the factors of one third and two thirds in (4).

Differentiating the complete channels gives
\[
 e_1'=z e_2,\quad c_1'=z b/3,\quad
 e_2'=-2z^2 a/3-R,\quad c_2'=-z^2 a-2R .
\]
The original determinant and numerator in scaled variables are \(c_1 e_1'-c_2 e_2'\) and \(c_1'e_2'-c_2'e_1'\). Thus at \(s=1/3\)
\[
 \Delta(z)=z^2 a(H+4b/9)+(b+2H)R>0,\qquad
 c_1'e_2'-c_2'e_1'=z\Delta(z).
 \tag{5}
\]
This checks the full two-contraction denominator at every real \(z\) in the ordered continuum reference. It also identifies its uniform normalization scale.

An explicit margin follows from the six spatial modes with \(q=q_0=2\pi\). Let \(\varepsilon_M=\sqrt{q_0^2+M^2}\). At \(s=1/3\), \(b\ge9e^{-M/3}\) by the exponential formula for \(V\). For these six modes \(G_q\ge e^{-q_0/3}/(2q_0)\), \(F_\varepsilon\ge e^{-\varepsilon_M/3}(1-e^{-q_0/3})/(4\varepsilon_M)\), and \((G_qF_\varepsilon)''\ge (q^2+\varepsilon^2)G_qF_\varepsilon\). Consequently
\[
 \inf_{|z|\le M}\Delta(z)\ \ge\
 \frac{324q_0^3}{\varepsilon_M}
 e^{-(M+q_0+\varepsilon_M)/3}(1-e^{-q_0/3}).
 \tag{6}
\]
All other modes remain in (5).

## The first lattice correction in the same canonical normalization

Use the exact modal formulas (4)–(7) of the [companion calculation][next]. For \(x=Nk\) and \(q=|x|>0\), the spatially dependent Wilson factor \(b_{\rm lat}=1+zh+W_s\) has \(b_{\rm lat}^{-1}=1-zh+O_M(h^2(1+q)^2)\). The scalar time pole \(A_f=b_{\rm lat}-\cosh E_f\) and the fermion energy obey
\[
 h^{-1}A_f=z_{\rm p}+O_M(h^2(1+q)^4),\qquad
 h^{-1}E_f=\sqrt{q^2+z_{\rm p}^2}+O_M(h^2(1+q)^4).
 \tag{7}
\]
For the first identity expand \(2m+\sum_i(1-\cos k_i)^2+(m+W_s)^2\) and divide by \(2b_{\rm lat}\). This gives \(h^{-1}A_f=z-z^2 h/2+O_M(h^2(1+q)^4)\). For the second identity expand
\[
 \cosh E_f-1=\frac{(b_{\rm lat}-1)^2+\sum_i\sin^2 k_i}{2b_{\rm lat}}
 =\frac{h^2}2(q^2+z^2)-\frac{h^3}2z^3+O_M(h^4(1+q)^4).
\]
The square \(z_{\rm p}^2=z^2-z^3h+O_M(h^2)\) absorbs the first correction. At zero spatial momentum \(E_f=|\log(1+m)|\) exactly. The scalar and vector winding kernels there are even analytic functions of the rescaled energy. Their use in (7) therefore has uniform smooth dependence at \(z=0\).

The gauge energy and the two clover form factors in the companion calculation have expansions in even powers of \(h\) after their leading \(h\) or \(h^2\) is removed. The two fermion winding kernels have the common factor \(b_{\rm lat}^{-1}\) and the scaled scalar kernel has the additional factor \(E_f/\sinh E_f=1+O_M(h^2(1+q)^2)\). It follows that the four canonically scaled channels
\[
 h^{-4}(c_1^{(0)},c_2^{(0)},e_1^{(0)},e_2^{(0)})
\]
are \((1-zh)\) times (4) at \(z_{\rm p}\), with \(O_M(h^2)\) errors. This includes their first \(z\)-derivatives and up to three \(s\)-derivatives near \(s=1/3\). To see uniformity, fix a small \(\varepsilon_0>0\) and treat \(0<|k|\le\varepsilon_0\) by the Taylor bounds (7). Both scaled energies stay comparable to \(q\ge2\pi\) there. The winding kernels and their derivatives at intermediate energies are bounded by a polynomial in \(q\) times \(e^{-c q}\). For \(|k|>\varepsilon_0\), both lattice energies have a fixed gap and their channels are exponentially small in \(N\), also after the derivatives. The wrapped tails of the continuum sums are exponentially small by the same weights. The zero spatial mode is handled by its analytic formula.

The central difference in \(t\), rescaled by \(N\), agrees with the \(s\)-derivative up to \(O_M(h^2)\) by the third \(s\)-derivative bound. Hence both scaled determinants acquire the square \((1-zh)^2\), which cancels in the quotient. The lower bound (6) then proves (1), including the slope \(1-z/N+O_M(N^{-2})\) in \(z\).

## An exact comparison test on a shifted physical window

For the interacting compact amplitudes put \(C_i=N^4 c_i/g^2\), \(E_i=N^4e_i/g^2\), and write a dot for \(N\partial_t^c\). This notation is used only in this section. No common field-dependent factor is extracted. The original complete objects become
\[
 \mathfrak D=N^9\delta/g^4,\qquad
 \mathfrak P=N^{10}(P/Z_N^2)/g^4,\qquad
 N\mathfrak m=\mathfrak P/\mathfrak D
\]
where the quotient is defined. For any proposed real scaled mass \(z\), define
\[
 H_c=C_2-E_2,\quad B_c=2E_2-C_2,\quad R_c=-\dot H_c,\qquad
 A=\dot C_1-z B_c,\quad U=\dot B_c-z C_1,\quad W=\dot E_1-zE_2 .
\]
Direct use of the original determinant identities gives, before any division,
\[
\begin{split}
 \mathfrak D&=-zC_1H_c+C_2R_c+C_1 W-C_2 U,\\
 \mathfrak P-z\mathfrak D&=(A-2W)\dot E_2+U\dot E_1 .
\end{split}
\tag{7a}
\]
All three discrepancies \(A,U,W\) vanish in (4)–(5), and the first two terms of \(\mathfrak D\) there are nonnegative and have sum (5). For instance, if the actual first two terms of \(\mathfrak D\) have sum at least \(d>0\), \(|C_1|+|C_2|\le L_0\), and \(|U|+|W|\le d/(2L_0)\), then \(\mathfrak D\ge d/2\). In that case the relative ratio error is bounded by \(2/d\) times the absolute second line of (7a). This is a test on complete source projections on the original regulator. Its estimates would need to be proved on the actual shifted window. Under exact thermal reflection \(A,W\) are even and \(U,R_c\) are odd, in agreement with the odd determinants. These parity relations alone give no bound on the three discrepancies at the prescribed separated times.

## The wider simultaneous bare-mass obstruction

For the original compact signed model let the coupling be \(g^2=K_0/\log N\) with \(K_0>0\), and use \(u=g^2/146279772979200\) as in the [actual PR 81 channel estimate][separation]. For any fixed \(M\), all its hypotheses hold at sufficiently large compatible periods throughout \(|m|\le M/N\). Indeed \(N u\to\infty\), so \(b_{\rm gap}=m+u\ge u/2\), and its bad-set parameter is at most \(N^{-3/2}\) eventually. Its actual complete-channel bound then gives
\[
 \max_i(|c_i|,|\tau_i|,|s_i|)
 \le 147456\,u^{-1}\exp(-Nu/40)
\tag{8}
\]
uniformly on this wider window. Here the original spinor rows, compact gauge measure and signed normalization from that bound are unchanged. For (8), its prefactor is at most \(73728/b_{\rm gap}\), and for large \(N\), \((N/3-1)\log(1+b_{\rm gap}/4)\ge Nb_{\rm gap}/20\). Consequently
\[
 \sup_{|m|\le M/N}\frac{N^9}{g^4}|\delta_N(m,g)|
 \le \frac{2(147456)^2 N^9}{u^2g^4}\exp(-Nu/20)
 \longrightarrow0 .
\tag{9}
\]
This is a stretched exponential bound on the original compact determinant throughout the full bare physical-mass window. The same argument works with \(m=-\gamma u+z/N\), \(|z|\le M\), for any fixed \(\gamma<1\), with the exponent and prefactor changed by fixed multiples of \(1-\gamma\). Equations (6) and (9) give a uniform comparison obstruction on a window of width \(N^{-1}\), extending the earlier \(N^{-4}\) bare window. They leave the determinant on the correctly additively shifted mass window unresolved.

Exact thermal reflection takes \(\delta(N-t)=-\delta(t)\) and \(P(N-t)=-P(t)\), so the two prescribed separated orientations \(N/3\) and \(2N/3\) have the same ratio and absolute denominator at every coupling. This identity preserves the obstruction (9), including when the full sources are used at both orientations. It provides no relative estimate on a shifted window.

## Replay

Run `OPENBLAS_NUM_THREADS=1 python3 -I -B verify_ordered_ward_next.py --mass-window`. The replay checks the continuum determinant identities and matches the exact finite-spacing channels with (1) at several positive, negative and zero scaled masses. The finite comparisons supplement the analytic bounds.

[ordered]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md
[next]: ordered_ward_next_coefficient.md
[separation]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage41_ward_20261124/mass/ordered_limit_separation.md
