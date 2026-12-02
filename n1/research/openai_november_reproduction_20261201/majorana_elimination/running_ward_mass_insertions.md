# Repeated mass insertions at the running coupling

Wilson–Majorana B08.3.3, [issue 107][issue], input [8b0c3461][input]. Human operator Li Botao. Calculation by OpenAI Codex. The massive-QCD definition [`Calibration.Transported`][qcd] starts from the full marked density. The chiral SU(5) lemma [`paid`][su5] evaluates a paid test on an admitted ferry with its own nonzero partition. Use the original signed thermal Majorana vacuum in every normalized Ward row. The source time is $j=N/3$, with $3\mid N$.

## The simultaneous remainder in two original signed rows

Write $C_1=N^4 c_1/g^2$ for the complete normalized scalar row, and $\dot C_1$ for $N$ times its centered time difference. In each row retain the exact affine-logarithm ratio, its complete linear-$g$ variation, and $g^2$ times the [extracted fixed-period quadratic coefficient][shift]. On the bare window $|m|\le M/N^4$ the difference between the exact row and this specific truncation obeys
$$
 \frac{\text{exact minus retained}}{Ng^2}
 \longrightarrow
 \begin{cases}
  \alpha_* & (C_1),\\
  -6\alpha_* & (\dot C_1),
 \end{cases}
 \qquad 0.6514278<\alpha_*<0.6514296 .
 \tag{1}
$$
Convergence is uniform for $90\cdot146279772979200\,\log N/N\le g^2\le K/\log N$ at fixed $K>0$, including its upper endpoint.

Indeed the original [compact channel bound, equations (9)–(17)][bound] makes all six canonical exact rows tend to zero uniformly there. The original current identities give $\dot C_1=S_2+2T_2$ in the canonical supercurrent and mixing rows. The normalized affine terms of these three scalar components are $O_M(N^{-3})$ by [the marked and vacuum finite parts][log]. Their complete linear terms are $O_M(N^{-3}g/\log(4/g^2))$ by [the fractional estimate][fractional], including the vacuum variation. Here $\log(4/g^2)$ tends to infinity uniformly. The quadratic coefficient of each normalized row is $\alpha_*\partial_m C^0+O_M((1+\log N)^2)$ with $C^0$ its ordered value. At $z=Nm=O_M(N^{-3})$, the [physical window][window] gives the scalar profile $-12z F_{|z|}(s)$ at $s=j/N$, with $F_0(s)=(1-2s)/4$, including one $z$ derivative and the scaled time difference. Consequently $N^{-1}\partial_m C_1^0\to-1$ and $N^{-1}\partial_m\dot C_1^0\to6$. Since $Ng^2$ tends uniformly to infinity, subtraction proves (1). The fixed-period coefficient in this statement leaves all cutoff-dependent subleading terms at the same power of $g$ inside the remainder.

The sharper interval in (1) uses identity of the integrands: the transverse expression $2G_0+4I_W$ is exactly the integral in [equation (1) of the Wilson pole cubature][cubature]. The pinned 2048-cell-per-axis result gives the displayed bounds. An independent replay at 128 cells per axis gave $6513635<10^7\alpha_*<6516440$.

## Exact recentering of the Wilson line

Now set $g_N^2=K/\log N$, $d=\alpha_*g_N^2$, and take bare mass $x=z/N-d$ with bounded real $z$. In the following calculation only successive insertions of the constant scalar self-energy on the complete ordered tree are summed. Its clover covariance includes the constant compact modes and is independent of the mass. Denote the flat thermal Wilson operator at mass $x$ by $D_x$ and its inverse by $G_x$. Through $k$ scalar insertions the inverse used in the tree is
$$
 G_x\sum_{\substack{0\le l\le k\\\mathrm{insertions}}}(-dG_x)^l,\qquad
 I-D_{z/N}G_x\sum_{\substack{0\le l\le k\\\mathrm{insertions}}}(-dG_x)^l
   =(-dG_x)^{k+1}.
 \tag{2}
$$
The spin matrices in the free symbol give a normal matrix at every momentum. With $w_\nu=1-\cos p_\nu$ at time-antiperiodic and space-periodic momentum $p$, its squared singular value is
$$
 x^2+2(1+x)\sum_{\nu\,\mathrm{axes}}w_\nu
       +2\sum_{\substack{\mu<\nu\\\mathrm{axis\ pairs}}}w_\mu w_\nu.
$$
For $x>-1$ its minimum occurs at spatial zero and $p_0=\pm\pi/N$. The operator norm of the defect in (2) is exactly $q^{k+1}$, where
$$
 q=\frac{d}{\sqrt{x^2+4(1+x)\sin^2(\pi/(2N))}}.
 \tag{3}
$$
At $z=0$, if $k$ is the least order giving fixed defect at most $\epsilon\in(0,1)$, then
$$
 \lim_{N\to\infty}\frac{k}{(Nd)^2}=\frac{2\log(1/\epsilon)}{\pi^2}.
$$
This follows by taking logarithms in (3), since $d\to0$ and $Nd\to\infty$. For fixed $z>0$ the square of the denominator of (3) minus $d^2$ equals $-2dz/N+O_z(N^{-2})$, so $q>1$ eventually.

The *complete* ordered vector row $C_2^0$ also has Taylor radius $d/q$ about $x$. In the [finite-period modal formula][modes] its zero-spatial term is
$$
 18\,\frac{(1+m)^{j-1}+(1+m)^{N-j-1}}{1+(1+m)^N}.
$$
At $1+m=e^{i\pi/N}$ the two numerator terms have nonzero sum, since their ratio is $e^{i\pi(1-2j/N)}$. Every nonzero-spatial pole has strictly greater distance from $x$ by the strict increase of the singular-value square above. The finite Fourier expression has no pole inside distance $d/q$. Thus at fixed $z>0$ its mass Taylor series diverges at the recentered argument for all sufficiently large $N$. Evaluation of $G_{z/N}$ itself is finite throughout the whole real window.

## Which insertion orders reach the physical separation?

For any fixed $0<c<1/3$, all complete canonical ordered rows and their scaled time differences computed with (2) tend to zero uniformly for $k\le cNd$, $|z|\le M$. In the recentered tree $C_2^0$ has a strictly positive physical limit by [equations (3)–(4)][window].

Choose $0<t<1$ sufficiently close to one that $c\log(1/t)<(1-t)/3$, and then choose $\nu<1-t$ with $c\log(1/t)<\nu/3$. On $|m-x|=td$ the least singular value of $D_m$ is at least $(1-t)d-M/N$ by the real-center gap. Conjugate by the diagonal multiplier $\exp(\nu d\,\mathrm{dist}(\text{time},0))$, using cyclic distance on the time circle. The two temporal hopping terms act on orthogonal complementary spin spaces. Their conjugation changes the operator by at most $e^{\nu d}-1$ in norm, also across the thermal seam. Resolvent perturbation now bounds each inverse block at separation $j$ or $j\pm1$ by $C_{t,\nu}d^{-1}e^{-\nu d(j-1)}$. The ordered clover covariance is bounded independently of $N$ at every displacement: the nonzero Gaussian Fourier symbol has two first-difference factors over the squared gradient, and the additional compact covariance is $1/(3N^4)$ per matching plane and color. The spatial sum, the canonical factors and the scaled time difference cost at most $C N^8$. Cauchy's estimate on this mass circle and summation of the geometric majorant bound the truncated reading by
$$
 C_{t,\nu} N^8 d^{-1}(1-t)^{-1}
             \exp\!\left[k\log(1/t)-\nu d(j-1)\right].
$$
Since $Nd=\alpha_* K N/\log N$, this bound tends to zero in the asserted range.

## The first two thermal arcs in the full scalar projection

For $z=0$ and any integer sequence $k/(Nd)\to b\ge0$, excluding $b$ at $l+1/3$ or $l+2/3$ for nonnegative integers $l$, the truncated full scalar row has limit
$$
 6\sum_{\substack{l\ge0\\\mathrm{thermal\ windings}}}(-1)^l
       \bigl(\mathbf1_{l+1/3<b}-\mathbf1_{l+2/3<b}\bigr).
 \tag{4}
$$
In particular it is $6$ throughout $1/3<b<2/3$, while the exactly recentered full scalar has limit zero. Both statements retain the spatial modes.

Indeed, for $n=j-1$ or $N-j-1$ let $a=1+m$. The degree-$k$ Taylor sum of $a^n/(1+a^N)$ from $a=1-d$ to $a=1$ is
$$
 \sum_{\substack{l\ge0\\\mathrm{thermal\ windings}}}(-1)^l
     \Pr\{\operatorname{Bin}(n+lN,d)\le k\},
 \tag{5}
$$
where $\operatorname{Bin}(v,d)$ counts successes in $v$ independent Bernoulli trials of probability $d$. Expand the winding geometric series in $|a|<1$ before differentiating at $1-d$. The partial binomial formula then gives (5). For each fixed winding the relative variance tends to zero and the term converges to its threshold indicator. The tail is summable uniformly: when $k\le (n+lN)d/2$ the binomial probability is at most $e^{-(n+lN)d/8}$ by the exponential Markov bound. The exact short arc enters the full scalar with $+6$, the long arc with $-6$ by the two thermal spin projections and the separated compact clover in [equation (7)][modes].

For nonzero spatial momentum $p$, the same equation weights the scalar time-transform of the inverse by $12N(\mathrm B-\mathrm E)G(j,p)$, with $\mathrm B,\mathrm E$ the original magnetic and electric clover form factors and $G$ the periodic gauge kernel. Their difference costs $C|p|^4$ from their common quadratic term. The gauge kernel costs $C|p|^{-1}\exp(-c_0 N|p|)$ for a fixed $c_0>0$ on the centered zone, also at either adjacent time. At $z=0$, (2)–(3) give a modewise truncated inverse bound of twice the massless inverse norm, hence its normalized temporal transform is bounded by $C(1+\log N)$ by summing inverse distances on the thermal grid. Summing over $Np\in2\pi\mathbb Z^3\setminus\{0\}$ gives $O(N^{-2}(1+\log N))$ for the entire nonzero-spatial contribution, uniformly in $k$. Its scaled difference costs at most one further factor of $N$. These estimates prove (4).

There is also a resolved transition in the scaled time difference. Put $s=1/3$ and $k=\lfloor sNd+y\sqrt{sNd}\rfloor$ for fixed real $y$. Holding $k$ fixed in the two time shifts gives
$$
 \lim_{N\to\infty}\frac{\dot C_1^{\,\mathrm{truncated}}}{\sqrt{Nd}}
       =-\frac{6e^{-y^2/2}}{\sqrt{2\pi s}} .
 \tag{6}
$$
Indeed adding a trial changes a binomial distribution function at $k$ by $-d\Pr\{\operatorname{Bin}(n,d)=k\}$. The short arc's centered difference therefore gives $-3Nd$ times the sum of the point probabilities for $j-2$ and $j-1$ trials. In both cases the variance divided by $sNd$ tends to one. Stirling's formula gives $\sqrt{sNd}$ times each probability tending to $e^{-y^2/2}/\sqrt{2\pi}$: in the factorial formula the logarithmic exponent expanded at the mean has quadratic term $-y^2/2$ and remainder $O_y((Nd)^{-1/2}+d)$. The other arc and all extra windings have exponentially small probabilities by the same binomial tail bound (with a fixed fractional gap from their means). The bound above on the spatial remainder survives the scaled difference. This proves (6).

For each compact link field $U$ one can make the exact split $D_x(U)=D_{z/N}(I)+[D_0(U)-D_0(I)-dI]$ in the original Berezin polynomial, including its source insertions. Equations (2)–(6) identify what explicit recentering restores in the repeated constant part of the open line. Controlling the remaining gauge-dependent insertions together with the original signed vacuum on this same mass trajectory is still required for the B08.3.3 endpoint.

Distinct internal OpenAI Codex reviewers `scope_review` and `transfer_review` checked the two signed-row defects and the full thermal pole, propagation bound, binomial arcs and centered-difference sign, respectively. The [exact rational replay](check_running_ward_mass_insertions.py) compares antiperiodic inverse powers to eight independent winding expansions through order nine. At period 768 it bounds the zero-spatial scalar pulse between $29/5$ and $6$ and its centered transition between $-48$ and $-36$ at the specified test orders. Run `python3 -IB check_running_ward_mass_insertions.py`.

[cubature]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/one_loop_mass.md
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8b0c34613808651fd7496435820249e08c632728
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[shift]: ordered_compact_one_loop_mass.md
[bound]: ../../stage41_ward_20261124/mass/ordered_limit_separation.md
[log]: compact_ward_log_coefficients.md
[fractional]: compact_ward_fractional_bound.md
[window]: ../../stage45_ordered_physical_ward_20261128/ordered_ward_physical_window.md
[modes]: ../../stage45_ordered_physical_ward_20261128/ordered_ward_next_coefficient.md
