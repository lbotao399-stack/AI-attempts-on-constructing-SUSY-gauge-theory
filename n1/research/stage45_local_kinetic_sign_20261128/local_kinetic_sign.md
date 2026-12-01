# A local compact Wilson sign and source test using the kinetic term

This is Wilson–Majorana C14 work under [Issue 14][issue] and [Stage 45][stage]. Work in the original thermal Wilson–Majorana regulator on the four-dimensional lattice. The links are arbitrary compact periodic SU(2) links, and the thermal seam is antiperiodic. Write
$$
 D_t=D_W(-t)=W-t+A,\qquad
 W=\frac12\sum_\nu(2-T_\nu-T_\nu^\dagger),\qquad
 A=\sum_\nu\gamma_\nu(T_\nu-T_\nu^\dagger)/2,\qquad t\ge0.
$$
Here $A^\dagger=-A$, $0\le W\le8$ is real and spin scalar, $T_\nu$ includes the adjoint transport, and $D_t^TC=CD_t$ for the unitary skew charge matrix $C$. Let $p_t$ denote the original real Pfaffian oriented at positive bare mass, and $p_{t,I}$ its ordered canonical Berezin coefficients. The radius-two coefficient envelope is $M_t=\max_I2^{-|I|}|p_{t,I}|$.

The following gives a sufficient condition in the actual compact measure for the signed source estimate. The localized tests concern finite matrices whose coefficients need only the original links in specified boxes. Their probabilities under the envelope-weighted Wilson measure remain a separate estimate.

## Exact sign and Wick criterion

Choose $\mu>0$ and define
$$
 H=W+\mu,\qquad G=(W+\mu+A)^{-1},\qquad
 J_\mu=W+A^\dagger H^{-1}A,\qquad a=\mu+t.
$$
The positive-mass operator $H+A$ is accretive. The following exact relations preserve the skew kinetic term:
$$
 \operatorname{Re}G=(J_\mu+\mu)^{-1},
 \qquad G(J_\mu+\mu)G^\dagger=H^{-1},
 \qquad D_tG=I-aG.
 \tag{1}
$$
Indeed $(H+A)H^{-1}(H-A)=H+A^\dagger H^{-1}A=J_\mu+\mu$. This equality uses skew-adjointness of $A$ and retains its noncommutation with $W$. Inverting the equality gives the first formula by $\operatorname{Re}G=G^\dagger H G$, and conjugating it by $G,G^\dagger$ gives the second.

If $J_\mu\succ tI$, then $R=\operatorname{Re}(I-aG)=(J_\mu-t)(J_\mu+\mu)^{-1}\succ0$. Thus $D_t=(I-aG)(H+A)$ is invertible. Since $J_\mu$ is independent of $t$, the same argument works for every $0\le t'\le t$. Continuation from positive bare mass proves $p_t>0$ at this fixed background.

The original Wick matrix admits a two-term decomposition,
$$
 D_t^{-1}C^{-1}
 = G C^{-1}+a\,G(I-aG)^{-1}G C^{-1}.
 \tag{2}
$$
The first term factors through $H^{-1/2}$ and its transpose with a skew contraction between. The middle inverse of the second term factors through $R^{-1/2}$ and its transpose with a skew contraction between. This follows from the identity that if $F$ has strictly positive Hermitian part $H_F$ and charge transposition $F^TC=CF$, then
$$
 F^{-1}C^{-1}
 =H_F^{-1/2}\big[(H_F^{-1/2}F H_F^{-1/2})^{-1}C^{-1}\big]H_F^{-T/2}.
$$
The inverse in brackets is a contraction before multiplication by the unitary $C^{-1}$, since its uninverted matrix has Hermitian part $I$. Charge transposition also holds for $F^\dagger$ and $H_F$, so the bracket is skew. Both $H+A$ and $I-aG$ have the stated charge transposition. In the last term of (2), $G C^{-1}=C^{-1}G^T$ places a $G$ on each row pair. Taking the direct sum of the two contractions gives, in the original site, spin and color coordinates, the Gram bound
$$
 h(e)= e H^{-1} e^\dagger
       +a\,eG(J_\mu+\mu)(J_\mu-t)^{-1}G^\dagger e^\dagger .
 \tag{3}
$$
Indeed the two row maps are $eH^{-1/2}$ and $\sqrt{a}\,eG R^{-1/2}$. For each even subset $I$, the exterior determinant compression and Hadamard bound, followed by a square root for the Pfaffian, give
$$
 |p_{t,I}|\le p_t\prod_{e\in I} \sqrt{h(e)} .
$$
Odd coefficients vanish. In particular $M_t=p_t$ whenever $\max_e h(e)\le4$. The representation includes every coefficient and its fully saturated case.

For $J_\mu-t\succeq\kappa I$, (1) gives the original diagonal estimate
$$
 h(e)\le(1+a/\kappa) eH^{-1}e^\dagger
       \le (1+a/\kappa)\,\mathcal D_N(\mu),\qquad
 \mathcal D_N(\mu)=\frac1V\sum_{p\ {\rm periodic}}\frac1{W_{\rm free}(p)+\mu}.
 \tag{4}
$$
To get the second inequality, expand the heat kernel of the covariant difference operator in parallel-transport paths. Each path block has norm one; taking absolute values loses the seam signs and leaves the scalar periodic heat kernel. Integrate with the positive mass factor. As $\mu\to0$ with $V\mu\to\infty$, the scalar sum tends to $2G_0\simeq0.3099$ by the zero-mode separation and four-dimensional shell bounds. For example at $\mu=0.01g^2$, $t=0.55g^2$ and $\kappa=0.08g^2$, the right side tends to about $2.48$. These numbers specify a sufficient radius test conditional on the stated gap. At a smaller margin near the critical coefficient, the exact diagonal in (3) admits the box test below without the worst-case estimate (4).

A useful separate bound controls the spatial mean of the correction in (3). Write $G=H^{-1/2} U H^{-1/2}$ with $\|U\|\le1$. Schatten Hölder gives $\|G\|_{\rm HS}^2\le\operatorname{Tr}H^{-2}$. The same scalar heat comparison or its square controls this trace by
$$
 \operatorname{Tr}H^{-2}\le C V(1+\log_+(1/\mu))+C\mu^{-2}.
$$
Since $R^{-1}\preceq (1+a/\kappa)I$, summing the second term of (3) over all $12V$ rows and dividing by $12V$ gives
$$
 \text{mean correction}
 \le C a(1+a/\kappa)\big(1+\log_+(1/\mu)+1/(V\mu^2)\big).
 \tag{5}
$$
For $\mu,t,\kappa$ of order $g^2$ at the logarithmic scale this tends to zero. This is a bound on the row mean and leaves a separate requirement for uniform control of every row.

## A finite-box lower bound in the actual compact fields

Let $\delta\in(0,1/2)$ and use a real partition $\sum_B\chi_B^2=1$ with bounded overlap and nearest-neighbor Lipschitz bound $C/L$. Each $\chi_B$ is supported at least one edge inside a box $B$ of diameter $O(L)$. Such partitions follow by translating a piecewise-linear bump on a grid of spacing $L$ and dividing by the square root of the sum of its squares. Let $W_B,A_B$ be the principal Dirichlet restrictions to the box. The diagonal of $W_B$ retains its contributions from edges leaving $B$, as in the zero-extended form. All box fields and cutoffs are interpreted with the original seam if the box crosses it. Define
$$
 \mu_+ = \mu+\frac{C_0}{\delta L^2},\qquad
 J_B^{\rm loc}=W_B+\frac{1-\delta}{1+\delta}\,
                     A_B^\dagger(W_B+\mu_+)^{-1}A_B .
$$
For $C_0$ and $C_1$ independent of the compact background, the global form satisfies
$$
 J_\mu\succeq
 \left[\min_B\lambda_{\min}(J_B^{\rm loc})
             -\frac{C_1}{L^2}\left(1+\frac1{\delta\mu}\right)\right]I .
 \tag{6}
$$

To show (6), for arbitrary Dirichlet-box vectors $z_B$, zero-extend them and set $w=\sum_B\chi_B z_B$. The partition is an isometry in the adjoint direction, so $\|w\|^2\le\sum_B\|z_B\|^2$. On a covariant bond the difference of $w$ is the weighted sum of the differences of the $z_B$ plus the sum of cutoff differences times their transported endpoint values. The first part has squared norm at most the sum of the box bond squares by $\sum_B\chi_B^2=1$. The second part is bounded in summed squares by $CL^{-2}\sum_B\|z_B\|^2$ by bounded overlap. Young's inequality with parameter $\delta$ gives
$$
 \langle w,(W+\mu)w\rangle
 \le \sum_B\left[(1+\delta)\langle z_B,W_B z_B\rangle+
          (\mu+C_0/(\delta L^2))\|z_B\|^2\right].
$$
Use these trial vectors in the variational identity
$\langle f,H^{-1}f\rangle=\sup_w(2\operatorname{Re}\langle f,w\rangle-\langle w,Hw\rangle)$
at $f=A v$. Maximizing each $z_B$ yields
$$
 \langle Av,H^{-1}Av\rangle
 \ge (1+\delta)^{-1}
       \sum_B\langle \chi_B Av, (W_B+\mu_+)^{-1}\chi_B Av\rangle .
$$
Here dividing out $(1+\delta)$ makes the mass in the inverse no larger than $\mu_+$, so the displayed lower bound is valid. Replace $\chi_BAv$ by $A_B\chi_Bv$ plus its commutator. The edge commutator has sum of squared norms bounded by $CL^{-2}\|v\|^2$, since $A$ is a finite sum of unitary nearest-neighbor transports times norm-one spin matrices. The inverse norm is at most $1/\mu$, so the reverse Young inequality retains the fraction $1-\delta$ of the main term with total loss $C(\delta\mu L^2)^{-1}\|v\|^2$. Scalar Wilson localization by the same edge difference formula gives
$\langle v,Wv\rangle\ge\sum_B\langle\chi_Bv,W_B\chi_Bv\rangle-CL^{-2}\|v\|^2$.
This proves (6). For $\mu$ and $\kappa$ proportional to $g^2$, boxes of side a sufficiently large constant times $g^{-2}$ make the loss a prescribed small multiple of $g^2$. The inverse in each box acts on that box alone.

Let $\nu_{M_t}$ be the positive compact law proportional to $M_t e^{-\beta S_W}dU$. For any chosen $\kappa>0$, let a box fail if its test in (6) does not reach $t+\kappa$ after the displayed error. If (4) is at most four and these failure events have total probability at most $\varepsilon<1/2$ under $\nu_{M_t}$, then the good backgrounds have $M_t=p_t$. The inequality $p_t\ge -M_t$ on every background gives
$$
 Z_{-t}\ge (1-2\varepsilon) Z_{M_t},\qquad
 \big\|\langle Q_{\rm src}\rangle_{-t}\big\|_\rho
      \le (1-2\varepsilon)^{-1}\|Q_{\rm src}\|_{2,\rho}.
 \tag{7}
$$
This is the original signed partition and permits arbitrary bounded gauge-dependent canonical coefficients. The missing probability estimate is a conditional lower-tail bound for the displayed local kinetic test and its associated Wick diagonal, under this compact envelope law. The [existing negative-mass conditional-density calculation][density] proves a scalar cube moment bound under the absolute-Pfaffian law. Extending that method to the kinetic and Wick tests and retaining the envelope-weighted normalization is a separate step.

## Testing the exact Wick diagonal inside the same boxes

The sufficient radius test can use the exact local diagonal even when the uniform bound (4) is too large. Assume $0<\mu,\kappa\le1$ and $0\le t\le1$, the hypothesis of (6) gives $J_\mu-t\succeq\kappa I$, and each tested local block satisfies $J_B^{\rm loc}\succeq(t+\kappa)I$. The unscaled Dirichlet form $J_{B,\mu}=W_B+A_B^\dagger(W_B+\mu)^{-1}A_B$ also satisfies this gap, by $\mu_+\ge\mu$ and the factor less than one in $J_B^{\rm loc}$. For a row $e$ in the core of $B$, let $h_B(e)$ be the expression (3) with the Dirichlet matrices in that box. For $\ell$ the distance of $e$ to the boundary,
$$
 |h(e)-h_B(e)|\le C(\mu\kappa)^{-4}
                       \exp[-c\min(\mu,\sqrt{\mu\kappa})\,\ell].
 \tag{8}
$$
The constants are independent of the field, lattice and box size.

The finite-range auxiliary matrix that gives the inverse in (3) is
$$
 \mathfrak L=
 \begin{pmatrix}
   W-t & A^\dagger\\
   A   & -(W+\mu)
 \end{pmatrix}.
$$
It is self-adjoint, nearest-neighbor, and its inverse has top-left corner $(J_\mu-t)^{-1}$ by exact Schur elimination. Dirichlet restriction of $\mathfrak L$ gives exactly the corresponding box inverse. The estimate $AA^\dagger\preceq8W$ follows by directionwise Cauchy–Schwarz and the identity
$[(T_\nu-T_\nu^\dagger)/2]^\dagger[(T_\nu-T_\nu^\dagger)/2]=2w_\nu-w_\nu^2$.
Thus $\|(W+\mu)^{-1}A\|\le\sqrt{8/\mu}$. The same bound holds for the principal Dirichlet restrictions since $A_BA_B^\dagger\preceq P_B AA^\dagger P_B$. The Schur inverse formula gives
$$
 \|\mathfrak L^{-1}\|,\|\mathfrak L_B^{-1}\|
   \le \mu^{-1}+\kappa^{-1}(1+\sqrt{8/\mu})^2
   \le C/(\mu\kappa).
$$
The inverses of $W+\mu$, $W+\mu+A$ and their adjoints and box restrictions have norm at most $\mu^{-1}$.

For the weighted estimate put $L_s=e^{s f}L e^{-s f}$ for a fixed real unit-Lipschitz spatial function $f$, repeated on internal and auxiliary coordinates. Each shifted nearest-neighbor block changes by $O(|s|)$ in norm for complex $|s|\le1$. Write the scalar form as $W=\frac12\sum_\nu d_\nu^\dagger d_\nu$, $d_\nu=T_\nu-I$. The identities $\|d_\nu H^{-1/2}\|\le\sqrt2$ and $\|H^{-1/2}\|\le\mu^{-1/2}$ give the relative perturbation bound
$$
 \|H^{-1/2}(H_s-H)H^{-1/2}\|
      \le C(|s|/\sqrt\mu+|s|^2/\mu)
$$
by expanding each product of shifted bond differences. On a Dirichlet box write each factor as $d_\nu P_B$ into the zero-extended lattice and its adjoint, which gives the same estimate. Thus $H_s^{-1}$ has a bounded centered factor through $H^{-1/2}$ for $|s|\le c_0\sqrt\mu$. Also $\|A_sH^{-1/2}\|$ and $\|H^{-1/2}A_s\|$ are bounded there, from the unshifted bound $AA^\dagger=A^\dagger A\preceq8W$ and the $O(|s|)$ shift. It follows that the analytic matrix
$$
 (J_\mu)_s=W_s-A_s H_s^{-1}A_s
$$
is bounded by an absolute constant throughout this complex disc. The same holds in each box. For real $s$ the adjoint of this matrix is $(J_\mu)_{-s}$. The first-order Taylor term therefore cancels in its Hermitian part. Cauchy's estimate for the uniformly bounded analytic matrix gives
$$
 \|\operatorname{Re}(J_\mu)_s-J_\mu\|\le C s^2/\mu
 \quad\text{for}\quad |s|\le \tfrac12c_0\sqrt\mu.
$$
Consequently the weighted inverse of $J_\mu-t$ has norm at most $2/\kappa$ when $|s|\le c_1\sqrt{\mu\kappa}$. The same bound holds in a box using its own gap. In the Schur inverse formula for $\mathfrak L_s$, each intervening factor $H_s^{-1}A_s$ or $A_s H_s^{-1}$ now costs at most $C/\sqrt\mu$, so the full weighted inverse still has norm at most $K=C/(\mu\kappa)$. The shifted inverses of $H$ and $H+A$ and their adjoints cost at most $2/\mu$ by ordinary accretivity and the nearest-neighbor $O(|s|)$ perturbation, if $|s|\le c_2\mu$. Taking $s=c\min(\mu,\sqrt{\mu\kappa})$ works for all factors. If $U=L^{-1}$ is one of these inverses and $\widehat U_B=P_B L_B^{-1}P_B$ is the zero-extended Dirichlet inverse, then on vectors supported in $B$,
$$
 U P_B-\widehat U_B=-U(1-P_B)L P_B\widehat U_B .
$$
The factor $(1-P_B)L P_B$ touches only the boundary layer. Consequently for an input localized from the source row by a product of box inverse factors, the difference is bounded by the weighted norm of that product times $C K^2 e^{-s\ell}$. The same statement holds for the top blocks of $\mathfrak L^{-1}$, since projecting internal auxiliary coordinates commutes with this weight and the Dirichlet cut. Expand
$$
 h(e)=eH^{-1}e^\dagger+a\,eGG^\dagger e^\dagger+
             a^2 eG(J_\mu-t)^{-1}G^\dagger e^\dagger .
$$
Telescoping the three products between global and box inverses uses at most three inverse factors, and an additional $K$ from the boundary correction. Applying the previous weighted inequality to each term gives (8).

Using boxes with a fixed fractional buffer to a core that covers the lattice, the condition $h_B(e)\le4-\eta$ on all core rows is sufficient in place of (4), for any fixed $\eta>0$ and large enough buffer. At $\mu,\kappa\asymp g^2$, a buffer of order $g^{-2}(1+\log(1/g))$ suffices. Along the logarithmic coupling path this is still sublinear in $N$. Each box gap and core radius condition uses only links internal to that box. Under the same compact law $\nu_{M_t}$, the union of precisely these local failures controls the probability $\varepsilon$ in (7). There is no need to replace the quadratic correction by its global Fourier mean.

## What the two kinetic tests predict perturbatively

The point of $J_\mu$ can be checked in the fixed trivial-background transverse Gaussian reference. Use a formally zero external mode, or the limit of the two lowest antiperiodic momenta as in the thermal Schur calculation. At gauge momentum $q$, write $w=W_{\rm free}(q)$, $s^2=\sum_\nu\sin^2q_\nu$, and $r=(w+\mu)^{-1}$. The transverse Ward identity gives $W_1 P=0$ on the zero external mode. The diagonal quadratic correction to $J_\mu$ is the Wilson tadpole plus $A_1^\dagger r A_1$. Its linear high/low block is $A_0^\dagger r A_1$. The free high block is the scalar $w+s^2 r$. Thus high minimization replaces $r$ in the gain by
$$
 r-\frac{r^2s^2}{w+s^2r}
        =\frac{w}{w(w+\mu)+s^2}.
 \tag{9}
$$
The color and spin contractions are the same as in the full thermal coefficient calculation. The resulting mean equals $3G_0$ plus the corresponding gain integral. As $\mu\downarrow0$ it increases to the full formal Wilson coefficient $\alpha_*$, by dominated convergence. In fact its shortfall is at most $\mu/(2+\mu)$ times the full mixing contribution, because $w^2+s^2\ge2w$.

For comparison, a different exact finite-range test can be formed from a nonnegative scalar function $R_0(W)$ with $W R_0(W)\preceq I/2$. The charge-symmetric matrix $D_t-D_tR_0D_t$ has Hermitian part
$$
 K_t=(W-t)-(W-t)R_0(W-t)+A^\dagger R_0 A .
$$
Its positivity also excludes all zeros along $0\le t'\le t$ since it decreases as a form along this interval. But its formal quadratic Schur mass is rigorously limited. At free momentum put $x=wR_0(w)\in[0,1/2]$. The tadpole is unchanged and high minimization leaves
$$
 \frac{x(1-x)w}{w^2(1-x)+s^2 x}
$$
as the kinetic multiplier. Its maximum over unrestricted $0\le x\le1$ is $w/(w+s)^2$, bounded above by $w/(w^2+s^2)$. On $w\ge s$ its maximum on $x\le1/2$ occurs at $x=1/2$ and is exactly half the full multiplier. In particular this happens on $w\ge2$. The [finite replay](verify_local_kinetic_sign.py) certifies that the corresponding portion of the full mixing integral exceeds $0.080$. To obtain the bound, use $x_i=\sin^2(q_i/2)$, $X=\sum_i x_i$ and $z=X-\sum_i x_i^2/X$. The full gain density is $(3-z)/(4X(1+z))$. Both $X$ and $z$ increase in each $x_i$, since $\partial_i z=((X-x_i)^2+\sum_{j\ne i}x_j^2)/X^2$, so the density is decreasing. The verifier sums rational lower corner weights on cells wholly within $X\ge1$, using the upper endpoint of each squared sine to evaluate a lower bound and rounding the reciprocal downward. With the exact upper bound $\alpha_*<0.665$ from the [pinned thermal coefficient enclosure][thermal], the formal scalar-function test has coefficient below $0.625$. Thus this latter family of preconditioners has a genuine loss at the commonly discussed formal coefficient about $0.6514$. The estimate is for the formal transverse quadratic matching only.

The optimized kinetic test (9) removes that particular formal coefficient loss. Closure still requires the conditional box gap and Gram probabilities in the original envelope law, the actual tuned mass, and the physical source hierarchy.

[density]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/sources/negative_mass_density_boundary.md


## Certificate and scope

For the rational bulk loss set \(x_i=\sin^2(q_i/2)\), \(X=\sum_i x_i\), \(Y=X^2-\sum_i x_i^2\). The mixing density from the pinned calculation is \(\frac14(4/(X+Y)-1/X)\). It decreases in each \(x_i\). Indeed for \(B=\sum_{j\ne i}x_j\) we have \(Y'=2B\) and \(Y/X\le 3X/4\le 3(1+B)/4\) by Cauchy–Schwarz. The convex quadratic \([1+3(1+B)/4]^2-4(1+2B)\) is nonpositive at both endpoints of \(0\le B\le3\), so differentiating the displayed density gives a nonpositive derivative. The replay encloses the squared sines by rational intervals on each reflected coordinate cube. It tests \(X\ge1\) on the lower corner and sums the upper-corner lower density with exact integer rounding.

The replay command is `python3 -I -B verify_local_kinetic_sign.py`. The rational bulk lower bound is \(0.080177650\) with 58,328 included cells. The actual noncommuting \(8^4\) thermal fixture has \(\lambda_{\min}(W-t)=-0.00322957\), \(\lambda_{\min}(J_\mu-t)=1.37014333\), and maximum original-coordinate Gram diagonal \(0.31434410\). The latter are numerical fixture results. The local operator and normalized source implications are proved above for arbitrary compact links satisfying their stated tests.

Human operator liukn-thp. An OpenAI Codex research agent derived the reduction and finite checks. A separately tasked OpenAI Codex agent reviewed the charge symmetry, source Gram, localization, perturbative ceiling and remaining probability hypothesis. The base is main 1393f147044ca7e3357b55e805cbdd4beca172c6. The local probabilities at a domain containing the actual interacting critical mass are open. C14 remains open and the canonical score is 40/100.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/14
[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72
[thermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b74549346ffb0ab49cb829d180e1a5911ed7796f/n1/research/stage45_20261128/thermal_schur_mass.md
