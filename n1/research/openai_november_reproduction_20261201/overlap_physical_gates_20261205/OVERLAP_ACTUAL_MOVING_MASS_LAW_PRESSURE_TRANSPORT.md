# Moving actual overlap terminal law via a nonnegative physical-mass degree

This is a moving-law comparison at the original positive adjoint AP terminal, not pointwise comparison in a frozen gauge measure. It gives a three-physical-mass **normalized pressure** test for the actual top law, and transports the literal absolute mark once the actual terminal cofactor remainder is controlled. All \(Q,\tau\), AP arcs, gauge collar, coupling and field histories are the original ones. Keep \(Q,\tau\) fixed as functions of the gauge history when varying \(m\); a genuinely mass-dependent terminal geometry needs separate control. No ambient small-pressure verification or score is claimed.

## Physical Pf polynomial and exact joint law

On every admitted gauge field set \(D_m=D+m(I-D)\), \(A_m=D_m+\tau Q^\dagger Q\), \(T_m=\operatorname{Pf}(C_{\rm Maj} A_m)\), with its standard orientation. The actual Majorana identities mean \(T_m\) is a real polynomial on real masses, up to a fixed field-independent convention; choose orientation \(T_1>0\). Indeed \(A_1=I+\tau Q^\dagger Q\) has positive determinant, and the same orientation is continuously connected to the identity within positive compatible contacts. All formulas are fieldwise, including \(T_0=0\).

By the exact previous contact whitening, \(B=I+\tau Q^\dagger Q\) and
\[
 B^{-1/2} A_m B^{-1/2}=\tfrac{1+m}{2}I+\tfrac{1-m}{2}\mathcal C,
 \qquad \|\mathcal C\|\le1.
\]
For any eigenvalue \(c\ne1\) of the actual possibly nonnormal contraction \(\mathcal C\), a corresponding determinant zero is \(m=-(1+c)/(1-c)\), and it lies in \(\operatorname{Re} m\le0\) since \(\operatorname{Re}[(1+c)/(1-c)]=(1-|c|^2)/|1-c|^2\). The \(c=1\) factors are constant even at \(m=-1\); the identity is a polynomial eigenvalue identity and makes no diagonalizability assumption. Every Pfaffian zero is also a determinant zero. Therefore, factoring the **real** polynomial \(T_m\), its real-root factors are \(m+h\) with \(h\ge0\), and each conjugate pair contributes \(m^2+2u m+u^2+v^2\), with \(u\ge0\). Its leading coefficient is positive by evaluating the factorization at \(m=1\). In particular
\[
 T_m(U)=\sum_{k=0}^{L} a_k(U)m^k,\qquad a_k(U)\ge0,
\]
where \(L\) is at most half the number of physical complex Grassmann coordinates. This result is for the actual shifted terminal Pfaffian; no such positivity is asserted for the signed numerator or its absolute value. Positive \(m\) implies \(T_m>0\) and the \(m=0\) nullness simply removes the corresponding lowest coefficients.

Let \(d\mu_g\) be the unchanged Wilson/collar measure and let \(Z_m=\int T_m\,d\mu_g\). On the **actual gauge space** enlarged only by an auxiliary integer \(k\), use \(a_k(U)m^k\,d\mu_g/Z_m\). Its gauge marginal is precisely \(\nu_m=T_m\,d\mu_g/Z_m\), the actual positive top law. Changing \(m\) is now exactly an exponential tilt of this joint law by \(k\log(m'/m)\). Define \(\Phi(x)=\log Z_{e^x}\). Then \(\Phi'=\mathbb E k,\ \Phi''=\operatorname{Var}(k)\ge0\). Conditional on \(U\), \(k\) is a sum of independent integers in \(\{0,1\}\) or \(\{0,1,2\}\), one for each normalized factor at \(m\). A deterministic power \(m^{k_0}\) just shifts that conditional degree. Thus its conditional variance is at most twice its conditional mean after subtracting the deterministic powers, but the between-history degree variance remains in \(\Phi''\). This is precisely why pointwise eigenvalue/degree bounds alone cannot silently replace the moving-law pressure.

## Actual three-mass test, and observed signed sources

For positive \(a,b\), take \(c=b^2/a\) and keep all three masses in the admitted physical interval when applying the test there. The joint likelihood is \((b/a)^k Z_a/Z_b\). Its conditional expectation given the gauge field gives the **actual** likelihood \(d\nu_b/d\nu_a\). Conditional Jensen therefore gives
\[
 \chi^2(\nu_b\|\nu_a)
 \le q_{a,b}:=\frac{Z_{b^2/a} Z_a}{Z_b^2}-1.
\]
Equivalently, the log of \(1+q_{a,b}\) is the centered second difference of \(\Phi\) on the true physical log-mass grid. Hellinger affinity likewise obeys
\[
 \int \sqrt{d\nu_a\,d\nu_b}\ \ge\
 \frac{Z_{\sqrt{ab}}}{\sqrt{Z_a Z_b}},
\]
by conditional Cauchy–Schwarz, and the sector-detector variance is not discarded. These normalized comparisons are invariant under multiplying every \(Z_m\) by a common constant or a fixed power of \(m\). At fixed cutoff all densities exist for positive masses; the conditions to obtain a useful cofinal bound are genuine control of that second difference and the original source moments.

Let \(J_m=n_m/T_m\) be the original real signed marked ratio in matched physical units, and \(H_a=\nu_a(|J_a|)>0\), the actual absolute mark scale in those units. Put \(E= \|J_b-J_a\|_{L^2(\nu_a)}\), and \(M=\|J_a\|_{L^2(\nu_a)}\). Then, writing \(\|\cdot\|_{\rm var}\) for the full total variation norm of a signed measure,
\[
 \max\!\left(
 \|J_b\nu_b-J_a\nu_a\|_{\rm var},
 \ \||J_b|\nu_b-|J_a|\nu_a\|_{\rm var}
 \right)
 \le \sqrt{1+q_{a,b}}\,E+\sqrt{q_{a,b}}\,M =:\mathcal E_{a,b}.
\]
Proof: split into a same-field mark change integrated in \(\nu_b\), bounded via Cauchy–Schwarz with \(\|d\nu_b/d\nu_a\|_2\), and the base mark times the actual likelihood change, bounded with \(\|d\nu_b/d\nu_a-1\|_2\). The absolute case uses \(||J_b|-|J_a||\le |J_b-J_a|\). In particular \(|H_b-H_a|\le\mathcal E_{a,b}\), and when \(H_b>0\), the two actual normalized literal absolute-source laws have TV distance at most \(\mathcal E_{a,b}/H_a\) (TV distance is half the full variation norm). The two original phase ratios \(\nu_m(J_m)/\nu_m(|J_m|)\) differ by at most \(2\mathcal E_{a,b}/H_a\). These statements compare **moving** measures, not two expectations under a fixed anchor; no likelihood is substituted for the original one. A base signed lower larger than its certified error can consequently be moved, but no base lower is supplied here.

The previous true micro-mass cofactor bound supplies \(E\) from an \(L^2(\nu_a)\) anchor in the actual positive row energies and genuine cross contractions, preserving original ordered terminal contacts. One may also use, for a fixed signed observable \(F(U)\), the simpler \(|\nu_b F-\nu_a F|\le \sqrt{q_{a,b}\operatorname{Var}_{\nu_a}F}\), since the likelihood fluctuation has mean zero. No comparison crosses \(m=0\), inserts a heavy mass, or conflates \(T_m\) with bare pressure. The missing conditions for a physical result are a cofinal small actual normalized pressure curvature on chosen positive micro-mass steps and the original relative absolute-mark moments; the joint-degree representation is not a bound on either.

## A genuinely controlled, very short micro-mass step on the actual trajectory

There is a cutoff-uniform use of this test even before finding a source-specific pressure curvature bound. The established running massless pressure lower is \(Z_{\rm bare,0}\ge e^{-CV}(1+\beta)^{-(9V+3)/2}\) in stripped Wilson units. The same independent class-plaquette upper-bound argument, dropping every unselected Wilson/collar factor \(\le1\), gives for the *pure gauge* normalizer \(Z_g\le e^{CV}(1+\beta)^{-(9V-9)/2}\); this step does not use a fermion bound. The true compatible positive shift at \(m=0\) has \(T_0\ge p(D)\) in the \(A_0\) normalization, by the determinant factor \(I+\tau QD^{-1}Q^\dagger\) whose Hermitian part is \(\succeq I\) on invertible fibers, and nonnegative raw extension through zero fibers. At \(m=1\), \(T_1\le(1+\tau)^{r/2}\) for \(r=\operatorname{rank}(Q)\) and \(\|Q\|\le1\). Any mass-independent canonical scalar prefactor cancels in the likelihood test. Consequently
\[
 \log(Z_1/Z_0)\le CV+6\log(1+\beta)+\tfrac r2\log(1+\tau).
\]
With \(\beta=4\log N\) and physical terminal rank fixed, this is \(O(V)\).

Write \(a=e^x,\ b=e^{x+\delta}\) with \(\delta\ge0\) and \(c=e^{x+2\delta}<1\). Convexity and monotonicity give
\[
 \log(1+q_{a,b})
 \le \delta\,\Phi'(x+2\delta)
 \le \frac{\delta}{|\log c|}\log(Z_1/Z_0).
\]
The first inequality is the difference of the two adjacent slopes; for the second use the chord from \(x+2\delta\) to 0 and \(Z_c\ge Z_0\). Thus in the actual microscopic range \(a,b,c\asymp N^{-2}\), a positive step \(\delta=o(\log N/V)\) makes the **actual moving top laws** asymptotically equal in chi-square. To reverse the orientation, use the separate exponential-tilt expression with third mass \(a^2/b\), or use the symmetry of TV. This genuine short-step bound improves the naive degree/operator-norm scale \(o(1/V)\); it does not give a comparable-order mass change, and cannot be iterated across a fixed log-mass distance without an independently summed error. No conclusion about the literal moving absolute law follows without its original relative marked moments.


The same pressure budget yields a quadratic, rather than linear, bound at short steps. For \(x<0\), the exact joint degree has \(\mathbb E_x e^{|x|k}=Z_1/Z_{e^x}\le e^{B}\) with \(B=\log(Z_1/Z_0)\). Thus \(\Pr_x(k>y)\le\min(1,e^{B-|x|y})\) for real \(y\ge0\), and integrating \(2y\,dy\) gives \(\Phi''(x)\le\mathbb E_x k^2\le(B^2+2B+2)/|x|^2\). The log chi-square bound is a double integral of \(\Phi''\) over two intervals of log-width \(|\delta|\). On any actual positive microscopic interval including the third pressure mass,
\[
 \chi^2(\nu_b\|\nu_a)
 \le \exp\!\left[C\,\delta^2\left(\frac{V}{\log N}\right)^2\right]-1 .
\]
This supplies a linear short-step TV control \(O(|\delta|V/\log N)\), but its total variation budget is not small if one sums this bound over a full order-one log-mass distance.
