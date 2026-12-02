# Critical bare mass of the full free thermal Ward fit

Li Botao, human operator. OpenAI Codex, B08, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107), input [6827945f](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/6827945f). Keep the [complete finite thermal comparison](finite_thermal_negative_ward.md), its spinors, four-leaf clovers, unmodified centered differences and vacuum-normalized determinants. Write $\mathfrak m_N=P/\widehat\delta$ for its Ward mass at the original time $N/3$. This computes the critical bare mass in the free comparison for the November [physical mass calibration](https://github.com/yang-mills-group/QCD/blob/9b2971888b9d525431bdb398ae2cb3ac33bf28e5/docs/mass-current-normalization.md).

## Scaling the full thermal sum

At a nonzero centered spatial momentum $k$, write $q_i=2\sin(k_i/2)$, $c_i=\cos^2(k_i/2)$, with spatial axis label $i$. Use the Wilson $A,E_{\rm f},x$ and photon $\omega$ of the companion proof. After summing the two transverse polarizations the electric, magnetic and mixed numerators are respectively
$$
 E=\frac{1+\cosh\omega}{2}\sum_{i\;\mathrm{axes}}c_i
              \sum_{j\ne i\;\mathrm{axes}}q_j^2,\qquad
 B=\sum_{i<j\;\mathrm{spatial\ planes}} c_i c_j(q_i^2+q_j^2),\qquad
 C=B\frac{\sinh\omega}{\sinh E_{\rm f}} .
$$
The first two are the four-leaf curl contractions. For the mixed entry the spatial Wilson numerator is the vector of $\sin k_i$. In a transverse polarization the magnetic axial vector is its cross product with the cosine-weighted polarization, while the electric vector is that weighted polarization times $\sinh\omega$. The resulting scalar triple product supplies the same squared cross product as $B$. This is the [projected pole trace](two_probe_ward_calibration.md) in the original spin order.

For temporal spin $\sigma=\pm1$ and fermion and photon directions $f,g\in\{-1,1\}$ let the forward clock length be $t=N/3$ and the reverse length $N-t$. Denote the length selected by a sign by $t_f$ or $t_g$, respectively. Each contribution has common weight
$$
 \frac{N^{-3}e^{-t_f E_{\rm f}-t_g\omega}}
 {4A\sinh\omega(1+e^{-NE_{\rm f}})(1-e^{-N\omega})} .
$$
We suppress the same color and spin constant in all columns. In these units its contributions to the full squared spin norm $p_\sigma$ and electric–full mark $Q_\sigma$ are
$$
 E(1-f\sigma x)+B(1+f\sigma x)+2fg C,\qquad E(1-f\sigma x)+fg C.
 \tag{1}
$$
The centered derivative multiplies both by $-\sinh(f E_{\rm f}+g\omega)$. These signs follow by expanding the positive and antiperiodically reflected Wilson poles. The reverse fermion image reverses the scalar and spatial gamma parts relative to the temporal gamma part. The reverse photon flips only the mixed term. At zero spatial momentum both columns coincide in each spin, with respective spin readings
$$
 p_+(0)=\frac{3}{N^4}\frac{(1+m)^{t-1}}{1+(1+m)^N},\qquad
 p_-(0)=\frac{3}{N^4}\frac{(1+m)^{N-t-1}}{1+(1+m)^N}.
 \tag{2}
$$
The notation $(0)$ in this display selects the spatial mode. These expressions include $m=0$ and both fermion arcs. Their centered multipliers are $\pm[(1+m)-(1+m)^{-1}]/2$.

Fix $K>0$ and set $m=\lambda/N$, $|\lambda|\le K$. At nonzero integer spatial mode $n$ put $z=2\pi|n|$ and $F=(z^2+\lambda^2)^{1/2}$. The scaled energies $NE_{\rm f}, N\omega$ tend to $F,z$. Then $x\to\lambda/F$, $N^2 E,N^2 B\to2z^2$, and $N^2 C\to2z^3/F$. In this scaling the common positive factor $2z^2$ can be removed from the two limiting numerators in (1). They become $2(1+fg z/F)$ and $1-f\sigma\lambda/F+fg z/F$. For any signs,
$$
 (fF+gz)\,[2(1-f\sigma\lambda/F+fg z/F)-2(1+fg z/F)]
       =-\sigma\lambda\,2(1+fg z/F).
 \tag{3}
$$
No division by a vanishing full transition is involved. The $n=0$ identity follows directly from (2). Therefore in the limiting, $N^4$-scaled columns, with a derivative scaled by one additional $N$, the identity is $2\partial Q_\sigma=\partial p_\sigma+\sigma\lambda p_\sigma$.

Here convergence has error $O_K(N^{-1})$ through one $\lambda$-derivative in each of $N^4p_\sigma,N^4Q_\sigma,N^5\partial p_\sigma,N^5\partial Q_\sigma$. To see this, on $0<|n|\le N^{1/8}$ use
$$
 2(\cosh E_{\rm f}-1)=
     [(A-1)^2+\sum_{i\;\mathrm{axes}}\sin^2 k_i]/A .
$$
After multiplication by $N^2$ the right side differs from $F^2$ by $C_K(1+z)^4/N$, with the same bound after one $\lambda$-derivative. The square root is taken away from zero since $z\ge2\pi$ and $N\sinh E_{\rm f}\ge c z$ in this ball. Use $E_{\rm f}=2\operatorname{arsinh}\sqrt{(\cosh E_{\rm f}-1)/2}$. Power series for the spatial trigonometric functions, and $\partial_\lambda(NE_{\rm f})=x/A$, give the stated errors for the residues and energies with a fixed polynomial in $1+z$. The denominators $1+e^{-NE_{\rm f}}$ and $1-e^{-N\omega}$ stay bounded below. The photon factor on either arc pays $e^{-c z}$, also between the exact and limiting exponent arguments. Thus the total error for each scaled mode and its derivative is at most $C_K(1+z)^C e^{-c z}/N$. Outside this ball photon damping beats every inverse power of $N$; the Wilson residue and its derivative grow at most polynomially there (the spatial Wilson term gives a uniform gap away from the original zero). The zero-mode formula (2) converges with its derivative by expanding $N\log(1+\lambda/N)$. These bounds justify summing the differentiated limits.

The limiting denominator is strictly positive. The [Wronskian representation](physical_ward_secant_variance.md) has nonnegative weights and (3) makes the denominator half the Wronskian in scaled units. At any nonzero axial spatial mode the forward–forward and reverse–reverse transitions have opposite energies $F+z$ and $-F-z$ with strictly positive full weights $2(1+z/F)$ in the same midpoint measure. Their contribution is strictly positive. Continuity gives a positive lower bound on compact $\lambda$ intervals. Applying (1) of the [companion proof](finite_thermal_negative_ward.md) and differentiating the quotient consequently gives
$$
 N\mathfrak m_N(\lambda/N)=\lambda+O_K(N^{-1}),\qquad
 \partial_m\mathfrak m_N(\lambda/N)=1+O_K(N^{-1}).                   \tag{4}
$$
This proves regularity and uniqueness of a zero in $[-K/N,K/N]$ for sufficiently large $N$.

## Outer masses and the whole cap

The fixed-mass estimates of the [thermal pole proof](finite_thermal_negative_ward.md) also give uniform control when $N|m|$ is large. Take $M=|\log(1+m)|$ and $S=\sinh M$. On the original cap $S$ is bounded above and below by fixed positive multiples of $|m|$. For $a=1+m$ the displayed Wilson gap identity in that proof still has $a+2-1/a>0$ for either sign. It gives $0\le E_{\rm f}-M\le C|k|$ since $\cosh E_{\rm f}-\cosh M\ge(E_{\rm f}-M)^2/2$. On $|k|\le c|m|$ the sign of $A-\cosh E_{\rm f}$ is the sign of $m$, and $1-x^2\le C |k|^2/m^2$. On the rest of the cube the bound $1-\operatorname{sgn}(m)x\le C |k|^2/m^2$ follows from $|x|\le1$. The first axial mode bounds both selected diagonals below by $cN^{-4}e^{-Mt}$ with an absolute $c$ for large $N|m|$; its forward damping costs at most a constant by the preceding energy bound. All reverse fermion terms relative to this scale cost $Ce^{-M(N-2t)}$. The small wrong-spin amplitude, after a centered derivative, costs at most $C/N$: on the forward arc multiply the suppressed amplitude $C|k|/|m|$ by $C(|m|+|k|)$ and sum the same exponential mode majorant; on the reverse arc use $(|m|+N^{-1})e^{-M(N-2t)}\le C/N$. For zero momentum (2) gives the same estimates directly. The spin norms are bounded below after including the mixed term since its relative size is at most $C/(N|m|)+C e^{-M(N-2t)}$.

In each selected spin the electric fraction tends to one when that spin selects the electric plane, and to zero otherwise. The electric spin is positive for $m<0$ and negative for $m>0$. The four negative derivatives divided by the respective spin norm thus equal $S,S$ for the full marks and $S,0$ in electric-selected and magnetic-selected order for the mixed marks, each within $C/N$. It follows in the entire outer range that
$$
 \frac{\widehat\delta}{2p_+p_-}= S+O(N^{-1}),\qquad
 \frac{P}{2p_+p_-}=\operatorname{sgn}(m) S^2+O(S/N),\qquad
 \mathfrak m_N=\operatorname{sgn}(m)S+O(N^{-1}).
$$
Choose $K$ large enough that these errors preserve both signs for $N|m|>K$. Together with (4), the comparator has a strictly positive denominator and exactly one bare-mass zero in the **entire original cap** for all sufficiently large admitted periods.

## Displacement at zero bare mass

At $m=0$ put $w=\sum_{i\;\mathrm{axes}}(1-\cos k_i)$. The signed scalar in the pole is
$$
 A-\cosh E_{\rm f}
   =\frac{w^2+\sum_{i\;\mathrm{axes}}(1-\cos k_i)^2}{2(1+w)}
   =\frac{|k|^4+\sum_{i\;\mathrm{axes}}k_i^4}{8}+O(|k|^6) .
$$
Thus $x=O(|k|^3)$ and $E_{\rm f}-\omega=O(|k|^3)$. Let $p=(p_++p_-)/2$ and $Q=(Q_++Q_-)/2$ in the following calculation only. From (1) the spin differences of the full and mixed numerators are exactly $2fx(B-E)$ and $-2fxE$, respectively. Since $B-E=O(|k|^4)$, the integrated difference $\partial p_+-\partial p_-$ is $O(N^{-6})p$. The zero mode gives zero derivative. For opposite arcs $f=-g$, the centered multiplier is $O(|k|^3)$, so their contribution to $\partial Q_+-\partial Q_-$ also costs $O(N^{-6})p$. On the matched arcs $f=g$, use
$$
 f\sinh(fE_{\rm f}+g\omega)x
     =(2+O(|k|^2))(A-\cosh E_{\rm f}),\qquad
 E+B+2C=4 E[1+O(|k|^2)] .
$$
Thus the difference $\partial Q_+-\partial Q_-$ is the sum over the matched arcs of their leading full weights times $(|k|^4+\sum_i k_i^4)/8$, with error $o(N^{-4})p$. The sum here is over the three spatial axes. All expansions are dominated after dilation by a polynomial in $1+z$ times $e^{-c z}$, as above. The spin-averaged derivatives satisfy $\partial Q/\partial p\to1/2$ by (3) and the nonzero limiting Wronskian. Also $p_+-p_-=O(N^{-5})p$ by the same mode estimate and (2). Inserting the spin sums and differences into the exact determinant yields
$$
 \mathfrak m_N(0)=\frac{\partial Q_+-\partial Q_-}{p}+o(N^{-4}).
$$
Indeed the leading numerator is $-2(\partial p)(\partial Q_+-\partial Q_-)$ and the denominator is $-4p\partial Q[1+o(1)]$, with $N|\partial p|/p$ bounded above and below at $\lambda=0$.

For $n\ne0$ the limiting matched-arc full weight is
$$
 \omega(n)=2z\frac{e^{-2z/3}+e^{-4z/3}}{1-e^{-2z}},\qquad z=2\pi|n|.
$$
The opposite arcs have zero limiting full weight, and (2) gives $3/2$ at zero. Hence, with all sums over nonzero spatial modes of $\mathbb Z^3$,
$$
 \lim_{3\mid N,\;N\to\infty}N^4\mathfrak m_N(0)
 =
 \frac{\displaystyle\sum_{n\ne0\;\mathrm{spatial\ modes}}\omega(n)
       [z^4+\sum_{i\;\mathrm{axes}}(2\pi n_i)^4]/8}
      {\displaystyle 3/2+\sum_{n\ne0\;\mathrm{spatial\ modes}}\omega(n)}
 = C>0 .
 \tag{5}
$$
If $m_N$ is the unique free zero in (4), the mean value theorem gives $N^4m_N\to-C$. The finite-volume coefficient includes the gluino and photon reverse arcs and the three electric spatial zero modes. Its certified rational enclosure and the small-cutoff sign tests are in the [finite replay](check_finite_thermal_negative_ward.py). Existence of the interacting zero at the prescribed logarithmic coupling requires the original signed numerator and determinant.

## Finite cutoffs and transfer to the signed gauge law

The interval replay encloses the complete Fourier sums (1)–(2) and their first mass derivatives. In (5) it proves
$$
 76894802667/10^8<C<76894802668/10^8 .
$$
On the shell $r=\max_i|n_i|$ there are $24r^2+2$ spatial modes, $6r<z<11r$. The shell's denominator and numerator contributions are at most $26\cdot88 r^3e^{-4r}$ and $52\cdot11^5 r^7e^{-4r}$ respectively. Beyond the retained radius 22 each geometric majorant has ratio below $1/2$. This also bounds the error from the infinitely many omitted positive modes.

At $N=36,39,42,45$, throughout the full mass cap, the replay gives $\widehat\delta/(2p_+p_-)>19/100$ and $(\partial_m P)/(2p_+p_-)>18/100$. It differentiates the unnormalized determinant before the latter division. In each nonzero spatial mode $\partial_m E_{\rm f}=x/A$, $\partial_m\sinh E_{\rm f}=x\cosh E_{\rm f}/A$; the zero mode is differentiated in (2). The mass interval is enclosed in one evaluation per period. Both endpoints of the cap give positive $P$ at $N=36$, so there is no free critical mass anywhere in the cap at that first cutoff. At $N=39,42,45$ the lower endpoint is negative and the upper endpoint positive. Each has one regular zero in the cap.

There is a quantitative consequence for the actual first period. Form the real matrix with rows $(\partial p_\sigma/p_\sigma,\partial Q_\sigma/p_\sigma)$ in positive, negative spin order. Its determinant is $P/(2p_+p_-)$ in vacuum units. At $N=36$, $m=-1/2592$ the comparator matrix has determinant greater than $31/10^6$ and Frobenius norm less than $41/100$. Its smaller singular value is greater than $3/40000$, since the product of its two singular values equals the determinant. Any real interacting matrix that gives the required negative lower sign must differ from this free one by **more than $3/40000$ in operator norm**. Along the straight line to a matrix of opposite sign there is a singular matrix, whose distance from the free matrix is at least its smaller singular value.

For a further comparison take $|Nm|\le K$ and restore the same divided-clover units in both physical problems. The bounds above give $p_\pm^{\rm free}\ge c_K N^{-4}$ and $\widehat\delta^{\rm free}\ge c_K N^{-9}$ from the compact limiting Wronskian. For the signed interacting rows the [separation and normalization estimates](physical_ward_heat_baths.md) give the bounds $C N^C\exp[-\theta\log(1+c_b/(128\beta))(t-1)]$ for a row and its square for a determinant, with the actual signed partition divided out. Consequently both interacting-to-free ratios for the spin norms, and the absolute interacting-to-free ratio for the determinant, tend to zero. This applies on every admitted period along the free critical trajectory. On the [compatible subpole tori](separated_ward_mass_derivatives.md) that trajectory is eventually negative with $-\beta m_N\to0$. There the upper logarithmic rates in units $N/\beta$ are at most $-b_{\rm pole}/3$ for the rows and $-2b_{\rm pole}/3$ for the determinant. Indeed every decay coefficient below $b_{\rm pole}-b$ holds on $-b/\beta\le m\le0$ for each fixed $0<b<b_{\rm pole}$; send $b$ to zero after the cutoff limit.

Finally, suppose a compatible original trajectory has a nonzero separated odd-source limit under the [stated fixed-degree and normalization hypotheses](../continuum/x3_b08_full_tube_odd_source_vanishing.md) and its physical Ward mass obeys $N\mathfrak m_N^{\rm int}\to0$. The odd-source theorem requires $\liminf(-\beta m_N^{\rm int})\ge b_{\rm pole}$ for its bare mass $m_N^{\rm int}$. Hence $N|m_N^{\rm int}|\to\infty$, and the outer estimate above at those *same bare masses* yields
$$
 \liminf\beta\big[\mathfrak m_N^{\rm int}
     -\mathfrak m_N(m_N^{\rm int})\big]\ge b_{\rm pole}.
$$
Here $\sinh|\log(1+m)|\ge -m$ for $m<0$, and $\beta/N\to0$. The statement constrains any such interacting calibration; existence of the trajectory and the lower-side sign are open.

Distinct OpenAI Codex AI reviewer `transfer_review` independently derived the affine mode identity, the clover spin differences, the zero-spatial contribution and the same finite-volume coefficient.

The [full compact weak-coupling calculation](fixed_period_compact_ward_sign.md) includes the central-holonomy covariance and gives first-cutoff exclusion and three root enclosures for the actual signed theory at sufficiently small common coupling.
