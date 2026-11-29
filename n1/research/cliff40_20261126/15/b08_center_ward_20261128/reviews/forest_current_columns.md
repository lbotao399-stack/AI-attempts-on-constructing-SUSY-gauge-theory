# Full current columns in the bare October forest interval

Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), Cliff40 15, Wilson–Majorana B08.3. Human operator Li Botao; OpenAI Codex, transfer calculation. Input `cd6cbb7a02ae01053dda05293f08af81f223b83f` with the [local commutator](electric_commutator_window.md), [two-arc rectangles](../sharper_current_window.md) and [forest kinetic moments](forest_magnetic_propagation.md). Let $V=N^3$, $3\mid N$, $\beta=4\log N/K_0$, $g_N^2=4/\beta$, and $\max(-1/2592,-3g_N^2/25)\le m\le1/2592$. Uniformly at separated times of the original dictionary and all masses in this interval,
$$
 \limsup_{N\to\infty}\ \sup_{m,t}\frac{-\log c_2(t)}{N\log N}\le6,
 \qquad
 \limsup_{N\to\infty}\ \sup_{m,t}
 \frac{-\log\lambda_{\min}(G(t))}{N\log N}\le6.                           \tag{1}
$$
Here $G$ is the complete four-output, two-source electric–magnetic Gram matrix normalized by the original $V Z_N$. The second bound includes every complex source direction.

## Relative derivative on the physical thermal columns

Write $M=M_g=(vF_m^{\rm can})^{1/2}$, $T=MKM$, $S=K^{1/2}M^2K^{1/2}$ on the full kinematic Hilbert space. The unitary polar factor of $K^{1/2}M=UT^{1/2}$ obeys $S=UTU^\dagger$. The thermal trace is always on physical inputs, with $\rho=T^N/Z_N$. For one original electric derivative $D=L_e^j+R_{e'}^j$, left on the outgoing and right on the incoming bond at the specified site, let $L=MDM^{-1}$ on smooth potential-centered vectors. On a kinetic transfer eigenvector of positive eigenvalue $s$, $ULU^\dagger=S^{1/2}DS^{-1/2}$. Indeed $M^{-1}U^\dagger=K^{1/2}S^{-1/2}$ on its domain and $UMK^{1/2}=S^{1/2}$. Apply $D$ to $K^{1/2}S^{-1/2}$, commuting $D$ through $K^{1/2}$ there. Kinetic eigenvectors are smooth, and this computation uses no inverse convolution on a differentiated density.

The already established bound on the complete density derivative gives
$$
 H_D=S^{-1/2}[D,S]S^{-1/2},\qquad \|H_D\|\le C(1+\beta).
$$
It follows by the $K^{1/2}$ congruence from $\|M^{-1}(D M^2)M^{-1}\|\le C(1+\beta)$, where $D M^2$ in this multiplier means the derivative of its coefficient. In any complete kinematic transfer eigenbasis (eigenvalues $\lambda_r,\lambda_s$) one has
$$
 (S^{1/2}DS^{-1/2}-D)_{rs}
 =-\frac{\sqrt{\lambda_r}}{\sqrt{\lambda_r}+\sqrt{\lambda_s}}(H_D)_{rs}. \tag{2}
$$
On one individual input eigenvector its squared output norm is at most $\|H_D\|^2$, summing every kinematic output $r$. The [original forest Casimir estimate](forest_magnetic_propagation.md) at power one bounds the kinetic vacuum expectation of $D^\dagger D$ by $C\beta$: each of $L_e^j,R_{e'}^j$ is bounded in squared form by its link Casimir and one uses the two-term triangle inequality. Conjugating back to the potential centered presentation gives
$$
 \|L\rho^{1/2}\|_2\le C(1+\beta).                                       \tag{3}
$$
Here and below the column norm includes the full kinematic output for a charged intermediate. Only the complete contracted current and the gauge-invariant test preserve the physical subspace.

For an elementary coherent row let $B=M^{-1}vF_m^{\rm can}[\lambda]M^{-1}$; take an individual canonical spin and color component before the fixed spin contractions. On smooth vectors the normalized electric primitive is exactly
$$
 \frac1\beta M^{-1}\{D,MBM\}M^{-1}
 =\frac1\beta\left(2 B L
     +M[D,M^{-1}BM]M^{-1}
     +[M^{-1}(D M^2)M^{-1}] B\right).                                     \tag{4}
$$
Indeed the two original coherent orders yield $(M^{-1}DM)B+BL$ before division by $\beta$; $M^{-1}DM-L=M^{-1}(D M^2)M^{-1}$. The derivative commutator $[L,B]$ is $M[D,M^{-1}BM]M^{-1}$. Formula (4) retains the density derivative on the indicated side of $B$.

The CAR norm of $B$ is bounded independently of $V,\beta$. For the creator order $M^{-1}BM=c^\dagger$ and its derivative is zero. For the annihilator order $M^{-1}BM=F^{-1}cF$, $F=F_m^{\rm can}$, whose linear CAR coefficient is the original canonical row of $B_m^{-1}(I,-A_{\rm can}^\dagger)$. Differentiating $B_m^{-1}$ gives $-B_m^{-1}(D B_m)B_m^{-1}$. Both $\|D B_m\|$ and $\|D A_{\rm can}\|$ are uniformly bounded: the derivative hits only the two specified link adjoint rotations and their orientations in the two nearest-neighbor shifts. Their generators and spin factors have fixed norm. Since $B_m\ge(1+m)I$ and $\|A_{\rm can}\|\le3$, the differentiated CAR row has bounded Euclidean norm. Conjugation back by $M$ costs at most $\sqrt{128}$ on the linear-CAR coefficient space. Thus the middle term in (4) is uniformly bounded. The same statements apply to $B^\dagger$ because it exchanges the two normalized coherent orders; the formal adjoint of the primitive uses $-D$.

Take any $g=I,f,A_\alpha,fA_\alpha$ from the local commutator witness. Both $g$ and $[L,g]=M[D,M^{-1}gM]M^{-1}$ have uniformly bounded norms: their conjugated test coefficients are scalar or linear-CAR words on a fixed plaquette of degree at most eight. Differentiating those words retains bounded coefficients and fixed degree, including repeated link occurrences. Hence (3) bounds $\|Lg\rho^{1/2}\|_2\le C(1+\beta)$. Equation (4), summed by the triangle inequality over $9V$ site, direction and color occurrences, gives
$$
 \|Q_\alpha^E g\rho^{1/2}\|_2+
 \|(Q_\alpha^E)^\dagger g\rho^{1/2}\|_2\le CV.                          \tag{5}
$$
The unmarked vacuum trace has unit mass in these inequalities. The estimates hold first on individual smooth eigenvectors and sum with the actual weights $w_s=\lambda_s^N/Z_N$. For the magnetic vertex the [original pointwise ordered contact](ordered_magnetic_norm.md) gives the independent operator bound $\|Q_\alpha^B\|+\|(Q_\alpha^B)^\dagger\|\le C\sqrt V$.

## A first-degree energy form for two omitted columns

Let $Y=\log(C_T/S)$ in the kinetic presentation, with $C_T=e^{40V}\lambda_0^{3V}$ as in the [complete form proof](complete_commutator_propagation.md). Write $H=\log(\lambda_0^{3V}/K)$ for the sum of nonnegative one-link costs. Since $e^{-Y}\le e^{-H}$, for every $\tau\ge0$,
$$
 (I+e^\tau e^{-H})^{-1}\le (I+e^\tau e^{-Y})^{-1}.
$$
Integrate with weight $1+\tau$. For $x\ge0$, $1+\int_0^\infty (1+\tau)/(1+e^{\tau-x})d\tau$ lies between $c(1+x)^2$ and $C(1+x)^2$: on $[0,x]$ the integrand lies between $(1+\tau)/2$ and $1+\tau$, and the upper tail is bounded by $(1+\tau)e^{x-\tau}$. Monotone convergence of quadratic forms proves $\|(1+H)u\|\le C\|(1+Y)u\|$. The one-link Bessel recurrence and the Casimir formula give $n_e\le\lceil\beta\rceil+H/\log2$ and hence $\|Du\|\le C[\beta\|u\|+\|(1+Y)u\|]$.

For the difference in (2), restrict the input to the entire interval $j\le Y<j+1$ and retain all output eigenvalues. Write $d=(1+\sqrt e)\sqrt{C_Te^{-(j+1)}}/2$ and $z_s=(\sqrt{\lambda_s}-d)/d$ there. Then $|z_s|\le(\sqrt e-1)/(\sqrt e+1)<1$. The multiplier in (2) factors as
$$
 \frac{\sqrt{\lambda_r}}{\sqrt{\lambda_r}+d}
 \sum_{k\ge0\ {\rm geometric\ series}}
    \left(\frac{-d}{\sqrt{\lambda_r}+d}\right)^k z_s^k .
$$
Bound the two diagonal factors acting on $H_D$ in each summand. This bounds the difference on the entire input interval by $C\|H_D\|$, uniformly in $j$; the individual-eigenvector bound used in (3) alone would not justify this assertion. Sum the unit input intervals by Cauchy–Schwarz with $\sum_{j\ge0}(1+j)^{-2}<\infty$. Together with the bound for $D$ this yields
$$
 \|S^{1/2}DS^{-1/2}u\|\le C(1+\beta)\|(1+Y)u\|
$$
on finite spectral sums. In the potential presentation write $Y=\log(C_T/T)$. Using (4) or the unchanged bilinear form for the two electric orders gives
$$
 |\langle u,Q_\alpha^E w\rangle|
 \le CV\big(\|(1+Y)u\|\,\|w\|+\|u\|\,\|(1+Y)w\|\big).                \tag{6}
$$
This is first proved on finite spectral sums and then on the actual witness and its omitted columns. Each local test applied to an input eigenvector lies in $\operatorname{Dom}T^{-1/2}$ by the original finite-word inverse bound, and all spectral cutoffs preserve that domain. Graph convergence there implies convergence of smooth differential forms since $T^{1/2}=MK^{1/2}U$ is smoothing at fixed cutoff.

## Both truncations in the witness

Let $Q_\alpha=a Q_\alpha^E+b Q_\alpha^B$. The commutator with $f$ has real thermal witness of magnitude at least $c|a|\beta^{-3}$ after rotating the phase of $A_\alpha$ appropriately; for $Q^E+Q^B$ take $a=b=1$. Fix unit input intervals for $Y_s$, with $P$ projecting onto their $J$-enlargement on either side. For each input $s$, denote $x=A_\alpha s$, $y=f s$ and write $x_0=(I-P)x$, $y_0=(I-P)y$. The exact subtraction of the first witness term is
$$
 \langle x,Q_\alpha y\rangle-\langle Px,Q_\alpha Py\rangle
 =\langle x_0,Q_\alpha y\rangle+\langle Q_\alpha^\dagger x,y_0\rangle
   -\langle x_0,Q_\alpha y_0\rangle .                                     \tag{7}
$$
The second witness term $\langle fA_\alpha s,Q_\alpha s\rangle$ loses only the bra tail. In (7) the first and second terms use untruncated full columns exactly covered by (5); its third term has both omitted columns.

For each of the three tests the [forest inverse moment and local tail proof](sharper_current_window.md) gives omitted ordinary thermal norm $C e^{-J/2}$. With graph weight $1+Y$ in place of $(1+Y)^2$, the omitted thermal graph norm is $C V e^{-J/2}$. Explicitly on $Y_s\le MV$ pull out $(1+MV+J)^2 e^{-J}$ from the squared upper tail, since $(1+Y_s+u)^2e^{-u}$ is decreasing at $u\ge J$. The remaining summed inverse moment is bounded. The exceptional thermal inputs have exponentially small mass after every fixed moment, using their individual polynomial inverse bound. The lower-output tail is controlled by $w_s\le e^{-NJ}w_r$ as before. Here $J$ is between two positive constant multiples of $\log N$.

Sums over $s$ in (7) use Cauchy–Schwarz in $w_s$. The terms with one omitted column cost $C(|a|V+|b|\sqrt V)e^{-J/2}$ by (5) and the magnetic operator norm. For the term with two omitted columns use (6) for the electric part and the ordinary magnetic operator norm. Both time orderings in the commutator are therefore covered by the total error
$$
 C(|a|V+|b|\sqrt V)e^{-J/2}
 +C(|a|V^2+|b|\sqrt V)e^{-J}.                                             \tag{8}
$$

## Rates and signed Ward readouts

For the complete current, and for each unit complex combination with $|a|\ge V^{-1/2}/\beta$, take $J=\lceil 6\log N+12\log\beta\rceil$. After division by $|a|$, (8) is bounded by $CV\beta e^{-J/2}+CV^2 e^{-J}=o(\beta^{-3})$. This follows from $V=N^3$. The positive retained witness then has size $d\ge c|a|\beta^{-3}$. The [two-arc rectangle comparison](../sharper_current_window.md) gives the exact propagated quadratic form at least $c d^2 e^{-N(J+1)}/[V(2J+2)]$. All factors outside the exponential cost $O(\log N+\log\beta)$ in its negative logarithm.

For $|a|<V^{-1/2}/\beta$, take the fixed one-sided spectral window of the [forest magnetic theorem](forest_magnetic_propagation.md). Its original magnetic norm in weights $w_s$ is at least $c\sqrt{V/\beta}$. On the same subset (5) bounds the electric norm times $|a|$ by $C\sqrt V/\beta$. Since $|b|>1/2$ eventually, the triangle inequality leaves a fixed positive fraction of the magnetic norm. The directed transfer ratio on this subset is bounded below by a positive constant, and restoring the physical time weights costs at most $e^{Ct}$ in the denominator. This case contributes zero to (1) after division by $N\log N$, even for complex coefficients and without reflecting $t$. These estimates prove (1).

At $K_0=1$ retain the original signed center configurations of total disagreement area at most $L N$, with each restricted integral divided by its own signed vacuum. The [ordinary forest total-area bound](../sparse_center_current.md) costs $-(7/2)L$ in units $N\log N$ for every fixed cofactor and the vacuum. Thus $2N$ faces suffice for relative Gram error of rate at most $6-7=-1$, uniformly over all complex directions. For the original two independent-history Ward numerator and determinant, telescoping the ordered products preserves the same absolute error rate. Dividing this error by the complete $c_2(N/3)^2$ costs at most $12$. Thus $4N$ faces give rate $12-14=-2$ for the sum of the two signed errors in these units. In particular a retained determinant at least $c_{2,\rm ret}(N/3)^2 e^{-\kappa N\log N}$ in magnitude for some fixed $\kappa<2$, together with $N(P/\widehat\delta)_{\rm ret}\to0$, would transfer that conclusion to the true untruncated ratio. The lower determinant and such masses remain to be proved. For the temporal centered complete-current norm, the existing [Schatten and log-convexity calculation](../electric_magnetic_gram.md#centered-time-differences-relative-to-the-complete-current) now gives an upper logarithmic rate of $36$ in units of $\log N$ for one plus the relative squared centered-difference norm at $N/3$.

## Full signed mass interval

On $|m|\le1/2592$ the two upper limits in (1) are at most $18$. This uses translation invariance of the original positive kinetic thermal trace, including at negative mass. Let $h_e$ be the nonnegative one-link energy $\log(\lambda_0/\lambda_{n_e}^{\rm link})$ for spatial link $e$. The original product convolution gives $H=\sum_{e\ {\rm spatial\ links}}h_e$ with mutually commuting summands. The [kinetic vacuum exponential moment](../magnetic_spectral_window.md#one-inverse-transfer-moment-of-the-finite-words) gives $\langle(1+H)^k\rangle_{\rm kin}\le C_kV^k$ for every fixed positive integer $k$. A fixed orientation has $V$ translates. Its sum of nonnegative $k$th powers is bounded by $H^k$, and the physical projection and kinetic thermal state are translation invariant. Thus $\langle h_e^k\rangle_{\rm kin}\le C_kV^{k-1}$. The original link recurrence $n_e\le\beta+4h_e$ gives $\|D\rho_{\rm kin}^{1/2}\|_2\le C(\beta+\sqrt V)$ via the two link Casimirs. Equations (2) and (4) and the bounded local commutators therefore bound the full electric column and its adjoint on each of the same test inputs by $CV(1+\sqrt V/\beta)$. For sufficiently large $N$ this is at most $CV^{3/2}/\beta$.

For a local test of link degree $k=4$ or $8$, each representation offset in its conjugated finite word has squared half-kinetic ratio at most $C_k(1+\sum_{e\ {\rm word\ links}} h_e)^k$. Repetition only contributes to the total degree. There are at most eight incident links, so the inverse thermal moment of that test is at most $C_k V^{k-1}$. By the upper and lower tail estimates preceding (8), its omitted ordinary and first-graph norms are at most
$$
 C_k V^{(k-1)/2}e^{-J/2},\qquad C_k V^{(k+1)/2}e^{-J/2}.
$$
For the graph estimate take $Y_s\le M V$ first, then use the individual degree-eight inverse bound and the exponentially small exceptional thermal mass. The input projection is physical and all local derivative estimates retain the complete kinematic output.

In the first pairing in (7), both $A_\alpha$ and $f$ have degree at most four. For $|a|\ge1/V$ the full electric or magnetic columns divided by $|a|$ cost at most $CV^{3/2}$, since the magnetic operator norm is at most $C\sqrt V$. The single-tail error divided by $|a|$ is therefore at most $CV^3e^{-J_1/2}$. The double-tail error after the same division is at most $CV^5e^{-J_1}$ by (6): its electric term costs $V\,V^{3/2}V^{5/2}$, and its magnetic term costs at most $V^{3/2}(V^{3/2})^2$. In the second pairing only the bra $fA_\alpha s$ is omitted; it has degree at most eight. This error divided by $|a|$ is at most $CV^5e^{-J_2/2}$. Use
$$
 J_1=\lceil18\log N+12\log\beta\rceil,\qquad
 J_2=\lceil30\log N+12\log\beta\rceil.
$$
The sum of the three error bounds is $o(\beta^{-3})$. The retained first term costs $\exp[N(J_1+1)](2J_1+2)$ in the squared comparison of the two thermal arcs. In the second term the input is exactly $s$ and the retained output satisfies $Y_r-Y_s\le J_2+1$. Therefore $w_s\le e^{t(J_2+1)}\lambda_r^t\lambda_s^{N-t}/Z_N$ directly in its squared Cauchy–Schwarz bound. At $t\le N/2$ the two costs have upper logarithmic rates $18$ and $15$ on speed $N\log N$.

For $|a|<1/V$ the electric competitor on the original [full-cap magnetic spectral set](../magnetic_spectral_window.md#explicit-exponent-on-the-full-cap) has norm at most $C\sqrt V/\beta$, whereas the magnetic norm there is at least $c\sqrt{V/\beta}$. Restoring its transfer weights costs at most $N^{10t}$.

For $t>N/2$, swap the two spectral indices to use the four adjoint vertices and time $N-t$. For those vertices the commutator is $-[Q_\alpha,f]^\dagger$. The [four local electric commutator rows](electric_commutator_window.md#eight-incidences-and-equal-time-weight) are adjoint pairs with fixed signs, so relabel and rotate the same bounded tests to obtain the identical commutator witness. The magnetic rows are also adjoint pairs up to sign, and the electric estimates include both orders in (5) and (6). This applies to every complex coefficient pair, including each minimizing direction. The largest of the directed costs at $\min(t,N-t)\le N/2$ consequently has upper rate $18$.
