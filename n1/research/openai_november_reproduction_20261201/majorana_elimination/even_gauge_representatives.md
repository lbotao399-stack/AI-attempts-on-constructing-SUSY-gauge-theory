# Local gauge observables for separated even Majorana sources

Wilson–Majorana C14/C18 and X3, [Issue 107][issue], input [29c0cff][input]. Human operator Li Botao. Calculation by OpenAI Codex. The chiral SU(5) target asks for a nonzero connected current–clover reading at spacelike separation on its selected vacuum. Its source normalization and current belong to that theory. Here we compute what an even fermion–gauge reading tests in the original thermal SU(2) theory below the one-loop mass coefficient. [SU(5) target, lines 128–139][su5] · [Massive-QCD coefficient norm and testing inequality][qcd]

Use the [signed subpole theorem][pole] with $-b/\beta\le m\le0$, $0<b<b_{\rm pole}$ fixed, $\beta=4\log N/K$ at fixed $K>0$ and its compatible equal-box tilings. Write $s=c_b/\beta$ with $c_b>0$ chosen small enough that on the good event $p_m>0$ and $\|D_m^{-1}\|\le1/s$. Here $p_m$ is the original oriented Pfaffian and $Z_m$ its thermal gauge integral. On the exceptional event the integral of the common undivided coefficient bound, divided by $Z_m$, is $\varepsilon\le C_b e^{-c\beta^2}$. This bound controls the vacuum and every $2k$ fine-row reading with cost $s^{-k}$ for unit rows. In particular the good positive mass is at most $1+\varepsilon$ in units of $Z_m$. The normalized original signed gauge reading, with the actual normalized gauge kernels, is denoted by $\nu_m$. Its total variation is at most $1+2\varepsilon$. Write $\omega_m$ for the same normalized reading including fermion marks.

## A local gauge representative of the original mass insertion

The mass derivative at fine site $x$ inserts $-\lambda_x^TC\lambda_x/2$ in the original exponential. On an invertible field its conditional reading is $\tfrac12\operatorname{tr}_{12}(D_m^{-1})_{xx}$, by differentiating the oriented Pfaffian. The trace runs over four spin and three color coordinates. At a zero the six undivided pair readings still exist.

Use the [finite-range inverse polynomial][prior] directly on the original $D_m$, including on exceptional fields. For sufficiently large $N$, $\|D_m\|\le9$. For degree $j\ge1$ put
$$
 r_j(x)=\frac{T_j((81+s^2-2x)/(81-s^2))}
                {T_j((81+s^2)/(81-s^2))},\qquad
 q=\frac{9-s}{9+s},\qquad
 P_{j-1}(x)=\frac{1-r_j(x)}{x}.
$$
Here $T_j(\cos t)=\cos(jt)$ and $r_j(0)=1$. On $[s^2,81]$ the bound is $|r_j|\le2q^j$ since the denominator is $(q^{-j}+q^j)/2$. On the whole interval $[0,81]$ one has $|r_j|\le1$, by monotonicity of $T_j$ on $[1,\infty)$ and its bound on $[-1,1]$. Markov's polynomial derivative inequality gives $|1-r_j(x)|\le 2j^2x/81$. In the singular-value decomposition, the matrix $P_{j-1}(D_m^*D_m)D_m^*$ acts by the scalar $(1-r_j(x))/\sqrt{x}$ on a squared singular value $x>0$ and by zero at $x=0$. Its norm on **every field** therefore obeys
$$
 \left\|P_{j-1}(D_m^*D_m)D_m^*\right\|
 \le \sup_{0<x\le81}\min\left\{\frac2{\sqrt x},\frac{2j^2\sqrt{x}}{81}\right\}
 \le\frac{2j}{9}.
 \tag{1}
$$
On good fields its difference from $D_m^{-1}$ costs at most $2q^j/s$. Take half the diagonal trace of the polynomial inverse at $x$. It is a gauge-invariant sum of closed Wilson paths with at most $2j-1$ hops, including the original spin matrices, the temporal seam and diagonal steps. It is real by $\gamma_5$-Hermiticity and $D_m^*P_{j-1}(D_mD_m^*)=P_{j-1}(D_m^*D_m)D_m^*$. Denote this local gauge reading by $g_j(x)$. For **any** bounded gauge spectator $O$ the original undivided mass mark obeys
$$
 \left|\omega_m\!\left(-\tfrac12\lambda_x^TC\lambda_x\,O\right)
          -\nu_m(g_j(x)O)\right|
 \le \|O\|_\infty
 \left[\frac{12(1+\varepsilon)}{s}q^j
       +\left(\frac6s+\frac{12j}{9}\right)\varepsilon\right].
 \tag{2}
$$
The six exceptional pair insertions cost $6/s$, while (1) controls the gauge polynomial there. Taking $j=\lceil\beta^3\rceil$ gives a range bounded by $2\lceil\beta^3\rceil$ fine links and an error smaller than every inverse power of $N$. This remains true after any fixed polynomial smearing and field rescaling. In particular, a connected mass-insertion–clover reading agrees with the covariance of two actual gauge observables to that accuracy, by applying (2) also to $O=1$. The gauge covariance still uses the original dynamical measure at the same mass.

## Two even centered sources of arbitrary degree

At a ratio-three blocking depth with fine-to-terminal side ratio $L$, the [centered kernel][contact] has mean map $B=L^{-1/2}Q_L$, $\|Q_L\|\le1$, and site-diagonal contact $c_L C_c^{-1}$ of norm at most $1/2$. Take $v=1/(Ls)\le1/16$. Let $F,G$ be even tests, each with supremum over gauge histories of its sum of absolute blade coefficients at most one. Their terminal sites are disjoint, with fine fermion cells at graph distance $d\ge1$. Their gauge coefficients and all cell transports are included in their respective supports whenever locality is asserted.

On a good history the full Wick covariance has norm at most $\gamma=9/16$. Its block between the two supports has norm at most $2v q^{\lfloor d/2\rfloor}$. Indeed the polynomial inverse above of degree parameter $\lfloor d/2\rfloor$ cannot join the cells in $2\lfloor d/2\rfloor-1$ hops. At $d=1$ use the zero polynomial and the good inverse bound. Multiplication by $C^{-1}$ is site local and unitary.

For a skew compression $X$ of size $2p$, the coefficient of $z^k$ in $\operatorname{Pf}(X+zH)$ is bounded by $\binom pk\|X\|^{p-k}\|H\|^k$. To see this, reduce $X$ by unitary congruence to paired skew blocks. Each choice of $p-k$ whole pairs leaves one principal Pfaffian of $H$ on their complement. This proof includes singular $X$. Interpolate the whole cross block between zero and its true value. Every intermediate matrix has norm at most $\gamma$ by convexity and block compression. For even words on both sides the first derivative vanishes at zero, since deleting one row in each block leaves two odd-dimensional blocks. The zeroth term is the product of the two conditional readings. With $\gamma=9/16$,
$$
 \max_{p\ge1}p\gamma^{p-1}=\frac98,\qquad
 \max_{p\ge2}p(p-1)\gamma^{p-2}=\frac{243}{64}.
$$
The maxima follow by consecutive-term ratios and are attained at $p=2,4$. Taylor's integral remainder bounds the conditional exchange by
$$
 \frac{243}{32}v^2q^{2\lfloor d/2\rfloor}.
 \tag{3}
$$
Absolute coefficient summation passes this bound from words to the stated tests with no degree or terminal-volume factor.

For each of the two supports, compress $B P_{j-1}(D_m^*D_m)D_m^* C^{-1}B^T$ to that support, take its skew part, and radially project it to the operator-norm ball of radius $v$. Explicitly, divide by $\max(1,\|\cdot\|/v)$. Add the actual conditional contact. Evaluating each even word by its Pfaffian with this matrix gives the gauge functions $g_j(F),g_j(G)$, each bounded by one on all histories. Their matrix inputs depend only on the corresponding transport cells, test coefficients and a collar of at most $2j-1$ additional fine edges. The projection is gauge covariant on each separate support. On good histories the unprojected skew matrix errs by at most $2v q^j$ and projection adds at most the same amount, since the target has norm at most $v$. The first derivative bound above gives error at most $(9/2)v q^j$ in either local conditional reading.

On the exceptional event, the full undivided reading of a word of degree $2p$ costs at most the common envelope. Expanding the mean rows and the same-history contact bounds the degree multiplier by $(1/\sqrt2+\sqrt v)^{2p}\le1$. This also bounds every word in the joint test by the same envelope. Thus
$$
 \begin{split}
 \left|\omega_m\big[(F-g_j(F))(G-g_j(G))\big]\right|
 &\le(1+\varepsilon)
 \left[\frac{243}{32}v^2q^{2\lfloor d/2\rfloor}
       +\left(\frac92 vq^j\right)^2\right]+4\varepsilon .
 \end{split}
 \tag{4}
$$
On a good field the left integrand after Wick evaluation is the conditional exchange plus the product of the two marginal errors. On exceptional fields bound its four original terms before integration. Each single residual, also with any bounded gauge spectator of norm one, costs at most $(1+\varepsilon)(9/2)vq^j+2\varepsilon$.

For the connected reading, subtract $\omega_m(F)\omega_m(G)$ and compare with $\nu_m(g_j(F)g_j(G))-\nu_m(g_j(F))\nu_m(g_j(G))$. Expanding the two residuals and using the single-residual estimate gives an error bounded by (4) plus $[2+2(1+2\varepsilon)] [(1+\varepsilon)(9/2)vq^j+2\varepsilon]$. At fine separation $d\ge c_0 N$ and $j=\lceil\beta^3\rceil$ this error decays faster than every inverse power of $N$. The bound holds simultaneously for arbitrary degrees and polynomial coefficient-sum growth. These two functions use the sampled joint gauge history. They can each be integrated to a function of fine links when their recursively pulled-back tag and edge dependencies are disjoint at each stage: the conditional product then factors successively by the [tagged-kernel calculation][tags]. The gauge covariance itself can survive. A proof of its nonzero physical limit and the signed Ward tuning on the same trajectory remain open.

## One bare polynomial for the joint fine and terminal hierarchy

The following filter gives one consistent Wick covariance for every choice of supports, using the unlifted Wilson matrix on all histories. Take $0<s\le1$, $k=\lceil9/s\rceil$, and the same residual $r_k$ as above. For even $\ell\ge2$, let $f_\ell(z)$ be the probability that at least $\ell/2$ of $\ell$ independent Bernoulli trials of success probability $z$ succeed. This is a degree-$\ell$ polynomial in $z$. With $z=1-r_k(x)^2$ use the polynomial $f_\ell(z)/x$, where the numerator vanishes at zero. Its degree is at most $2k\ell-1$. Applying it to $D_m^*D_m$ and multiplying by $D_m^*$ gives a bare-link operator of range at most $4k\ell-1$.

For $0\le x\le81$ we have $0\le z\le\min(1,4k^2x/81)$ by the derivative bound above. Markov's probability inequality for the number of successes gives $f_\ell(z)\le\min(1,2z)$. The filtered inverse therefore satisfies
$$
 \sup_{0<x\le81}\frac{f_\ell(1-r_k(x)^2)}{\sqrt{x}}
 \le\frac{\sqrt8\,k}{9}<\frac4s .
 \tag{5}
$$
It acts by zero on the zero singular space. On $[s^2,81]$ one has $|r_k|\le2q^k\le2e^{-2}<1/2$. Thus $z\ge3/4$ and the binomial lower-tail bound gives $1-f_\ell(z)\le e^{-\ell/8}$ by Hoeffding's inequality. On a good field the inverse error is at most $e^{-\ell/8}/s$.

Insert this single filtered inverse in each conditional physical covariance with its original charge matrix and exact contact. One may take the skew part before Wick evaluation. On terminal rows its norm is at most $1/2+4v\le3/4$ on all fields. The good-field error has norm at most $ve^{-\ell/8}$. Since $\max_{p\ge1}p(3/4)^{p-1}=27/16$, the integrated absolute error of each normalized terminal reading with coefficient sum at most one is bounded by
$$
 (1+\varepsilon)\frac{27}{16}v e^{-\ell/8}+2\varepsilon .
 \tag{6}
$$
The maximum over words may be taken before the gauge integral. On the exceptional event the two undivided terms cost at most one common envelope each. Choosing $\ell=2\lceil\beta^2/2\rceil$ gives superpolynomial accuracy with range at most $4\lceil9/s\rceil\,2\lceil\beta^2/2\rceil-1$ before the cell transports. The proxy is a Gaussian reading conditional on the very same gauge history. Its gauge integral is generally a mixture of Gaussians.

For $r$ additional original fine linear rows $f_1,\ldots,f_r$, the error in their ordered mark together with a unit terminal test is at most
$$
 \left(\frac{32}{s}\right)^{r/2}
 \prod_{i=1}^{r}\|f_i\|
 \left[4(1+\varepsilon)(v+1/32)e^{-\ell/8}+2\varepsilon\right].
 \tag{7}
$$
For gauge-dependent rows take the supremum of the norm product. To prove (7), orthonormalize the fine rows and retain their exterior volume, bounded by the displayed product. An exterior volume of zero gives a zero mark. For the norm estimate only, weight each orthonormal fine row by $\sqrt{s/32}$. Stacking these rows with the actual terminal map $B$ gives squared operator norm at most $1/L+s/32$. Their joint covariance, including the terminal contact, has norm at most $1/2+4v+1/8\le7/8$ on every field for the filtered inverse. On the good fields the physical covariance obeys the same bound and the matrix error is at most $(v+1/32)e^{-\ell/8}$. Apply the Pfaffian coefficient inequality with $\sup_{p\ge1}p(7/8)^{p-1}<4$. On an exceptional field expand the terminal noise as in (4); each weighted fine insertion contributes $1/\sqrt{32}$ to the common bound. This argument permits either parity for the fine list and retains every original contact. Removing the weights gives (7) for the unmodified physical readings.

For the original mass insertion, the filtered half trace has absolute value at most $24/s$ on every field. It is a polynomial of adjoint Wilson paths of length at most $4k\ell-1$. For link derivatives choose the generator with adjoint frequencies $0,\pm1$, corresponding to the fundamental flow $\exp(it\sigma_3/2)$ and its conjugates. A derivative of order $h$ of this gauge polynomial along any ordered list of such link flows has supremum at most $(24/s)(4k\ell-1)^h$. Indeed each separate flow angle enters a path with trigonometric degree at most the path length. Apply the trigonometric Bernstein inequality successively in the $h$ variables, using their given order if several act on the same edge. This bounds derivatives of the polynomial representative. Transferring link derivatives of the physical undivided source requires estimates for the differentiated error.

The prior fine-hierarchy theorem already supplies a positive local gauge density and a finite-range lifted covariance at range $C\beta^3$. Equations (1)–(7) retain the original signed gauge law, give a polynomial of its bare links for the site mass, and quantify the two propagations needed to connect even terminal tests with adjustable collars. OpenAI Codex's distinct scope reviewer checked the singular-field bound, both Pfaffian constants, the exceptional-event estimates, joint gauge support and bounded bare filter. [Exact replay](check_even_gauge_representatives.py) · [Earlier local hierarchy][prior]

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/29c0cff3c06d18320a7c315f1dfa7a7769146429
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/SU5ExactJointTarget.lean#L128-L139
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L24
[pole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md
[prior]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_local_hierarchy.md
[contact]: terminal_source_contact.md
[tags]: buffered_averaged_reflection.md
