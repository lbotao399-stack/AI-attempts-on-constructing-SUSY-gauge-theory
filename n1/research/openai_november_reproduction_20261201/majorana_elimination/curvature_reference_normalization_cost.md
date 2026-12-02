# Normalization cost of the curvature-only reference at the negative endpoint

Use the same physical mass interval, $\beta=4\log N$, curvature-only mask, and reduced contraction $D$ as in [the separated-source estimate](saturated_odd_source_locality.md). The November chiral [`rate` and `paid`][chiral] compare readings with their partition factors on an admitted family. Here the partition price for the actual Majorana comparison can be bounded from below. Write $Z_{\rm abs}=\int e^{-\beta E}|p|\,dU$, with $p$ the original oriented vacuum, and let $Z_\kappa$ integrate $e^{-\beta E}|p_*|e^{-\kappa S}$, where $S=\operatorname{Tr}(D^\dagger D)/2$ and $\kappa=7/32$ as in (1) of the companion proof. At the fixed endpoint $m=-1/2592$, with no box sites added, there is an absolute $c>0$ such that
$$
 \log\frac{Z_*}{Z_m}\ \ge\ \log\frac{Z_\kappa}{Z_m}\
 \ge\ \log\frac{Z_{\rm abs}}{Z_m}+c\,N^{\,4-3/2^{34}}.                 \tag{1}
$$
The signed physical partition $Z_m$ is positive by the original transfer trace. The loss beyond $Z_{\rm abs}$ is already present before taking the signed mean. The proof below gives a mass-dependent bound also for a moving negative mass.

## One plaquette forces reduced spectral weight

Select the positive $1,2$ plaquette based at each original site $x$. With $q_p=\operatorname{tr}_{\bf2} U_p/2$, its group distance to the two central elements is $\arccos|q_p|$ in fundamental eigenphase units. Let $M$ count the selected faces where this distance is at least $h$. Take $0<h\le10^{-3}$ and assume $4\cdot10^6L\sin^2 h\ge d_0^2/4$, where $L$ here is the mask's bound on the number of nearby faces. On such a face the [adjoint curvature argument](anchored_wilson_majorana_phase.md) forces the weight to be one at its root $x$ and at each of its eight nearest neighbors. Indeed each of these sites is within distance one of a corner, inside the radius-three mask.

For a unit spin-color coordinate at $x$ insert its active column $e$ and set $v=G^{-1}Je$. Then $\|(Gv)(x)\|=1$. The diagonal Wilson–tilt block has norm at most five, its eight hopping blocks have norms at most one, and $J^\dagger v$ contains these nine site blocks with full weight. Cauchy–Schwarz gives $1\le\sqrt{33}\|J^\dagger v\|$. Therefore $\|De\|^2\ge1/33$. The twelve columns for each selected root are orthonormal, also when neighboring stencils overlap. For every positive integer $j$, scalar Jensen in the spectral measure of $D^\dagger D$ on each such column gives
$$
 \operatorname{Tr}[(D^\dagger D)^j]\ \ge\ 12 M\,33^{-j}.                \tag{2}
$$

## One-link lower bound in the original absolute vacuum

Condition on every link except the first edge of the selected face. Left multiply that link by a fixed one-parameter subgroup of $SU(2)$ of fundamental eigenphases $\pm\theta$. The relative face rotation has these same class distances, by bi-invariance. If the starting face is within $h$ of the center, every shift with $3h\le|\theta|\le4h$ sends it to distance at least $2h$ by the triangle inequality on $SU(2)/\{\pm I\}$. Along that orbit $p$ is a trigonometric polynomial of degree at most 24. Each adjoint entry has degree two and each varied bilinear pairs the two endpoints. Each term of the original Pfaffian uses at most twelve such entries. This is the [one-edge degree bound][degree] applied to the true vacuum, including its zeros.

For $j=0,\ldots,48$ choose $\tan(\theta_j/2)=h(256+j)/160$. From $s-s^3/3\le\arctan s\le s$ these angles lie in $[3h,4h]$. Multiplying the trigonometric polynomial by $(1+s^2)^{24}$ at $\theta=\pm2\arctan s$ gives a polynomial of degree at most 48 in $s$. Interpolation at zero uses the real weights
$$
 \lambda_j=(-1)^j\binom{255+j}{j}\binom{304}{48-j},\qquad
 \sum_{\substack{0\le j\le48\\\mathrm{nodes}}}|\lambda_j|<2^{236}.
$$
The weights are independent of $h$, and $(1+s^2)^{24}\le2$ on the nodes. For each of the two choices of sign, this bounds $|p(U)|$ by $2\sum_j|\lambda_j|\,|p(U_{\pm\theta_j})|$ with the original row order.

The dependence of the six Wilson staples on the shifted fundamental link gives exactly $E(U_\theta)-E(U)=A(1-\cos\theta)+B\sin\theta$ with $|A|\le6$. Choose the common sign of the 49 shifts so that the sine term is nonpositive. Then their energy increases are at most $48h^2$. Integrate over the center-near initial links and separate the two sign choices before the Haar changes of variables. Each image is included in the noncentral event. The conditional probability of the noncentral event under the original absolute vacuum is therefore at least
$$
 \frac{1}{1+2^{238}\exp(48\beta h^2)}.                                  \tag{3}
$$
Only exteriors with nonzero conditional mass are needed. Summing the conditional expectations gives the same lower bound times $N^4$ for $\mathbb E_{\rm abs} M$.

On $|p|>0$ the exact paired identity is
$$
 \frac{|p|}{|p_*|}
 =\det(I-D^\dagger D)^{1/4}
 =\prod_{j\ \mathrm{pairs}}\sqrt{1-|q_j|^2}.
$$
Thus $\log(|p_*|e^{-\kappa S}/|p|)\ge(1/2-\kappa)S$. Jensen under the absolute physical law, followed by (2)–(3), gives
$$
 \log\frac{Z_\kappa}{Z_{\rm abs}}
 \ \ge\ \frac{6(1/2-\kappa)}{33}
           \frac{N^4}{1+2^{238}\exp(48\beta h^2)}.                      \tag{4}
$$
A physical zero carries no absolute-vacuum probability; its contribution to the positive numerator can only increase this bound. Take $h=2^{-20}$. The mask condition follows from $L\ge1$, $\sin h\ge2h/\pi$, and $d_0\le1/2592$. Since $192h^2=3/2^{34}$, (4) proves (1). Alternatively $h=d_0/(1024\sqrt L)$ satisfies the same mask condition. Along $0<d_0\le -m\le1/2592$ with $\beta d_0^2$ bounded, (4) gives $\log(Z_\kappa/Z_{\rm abs})\ge cN^4$, with $c>0$ depending on that bound.

## Subtracting more vacuum terms

For the same mask truncate the exact log determinant of $I-D^\dagger D$ after $k\ge0$ terms, and let $Z^{(k)}$ integrate the resulting absolute weight
$$
 e^{-\beta E}|p_*|\,
 \exp\!\left[-\frac14\sum_{\substack{1\le j\le k\\\mathrm{logarithm\ series}}}
                         \frac{\operatorname{Tr}[(D^\dagger D)^j]}{j}\right].
$$
This is a comparison partition. The original field and source normalizations in the signed functional are unchanged by its definition. All eigenvalues of $D^\dagger D$ lie in $[0,1]$. Keeping the first omitted nonnegative term on $|p|>0$, and applying (2)–(3), gives, for every $k$, also depending on $N$,
$$
 \log\frac{Z^{(k)}}{Z_{\rm abs}}
 \ \ge\ \frac{3}{(k+1)33^{k+1}}\,
          \frac{N^4}{1+2^{238}\exp(48\beta h^2)} .                      \tag{5}
$$
For the fixed endpoint and $h=2^{-20}$, any choice with $\log(Z^{(k)}/Z_{\rm abs})=O(N)$ must satisfy
$$
 \liminf_{N\to\infty}\frac{k}{\log N}
 \ \ge\ \frac{3-3/2^{34}}{\log 33}.
$$
Indeed (5) forces $(k+1)\log 33+\log(k+1)\ge(3-3/2^{34})\log N-O(1)$. On a subsequence with bounded $k/\log N$ the logarithmic correction divided by $\log N$ vanishes. The necessary growth gives no upper estimate on the remaining tail.

The locality gain for each source at $t=N/3$ has logarithm of order $-N$ at fixed $d_0$. The lower bound (1) grows faster than $N$ on the same mass family. Multiplication of that absolute locality estimate by $Z_\kappa/Z_m$ leaves the signed Ward numerator uncontrolled. A relative signed estimate must retain cancellations or use a different normalization.

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14, [Issue 107][issue], input [f9682fff][input]. Distinct OpenAI Codex AI review and contributions by `transfer_review` on the full-site columns, sign choice in the Wilson energy, interpolation nodes and the omitted logarithm terms. [Exact interpolation and cofactor replay](check_saturated_odd_source_locality.py)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f9682fffec94120e872d8a8b2dae412216f7f7ec
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L77
[degree]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/sign.md
