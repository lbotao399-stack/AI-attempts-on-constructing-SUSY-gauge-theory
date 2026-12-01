# Recovering the October pure one-loop slope from finite-torus Hessians

For each positive block side $L$, October sets the infrared parameter to $1/L$. On a periodic lattice of side $n$ let $P$ be the source functional `PoleTest`, evaluated on a link perturbation about the identity. It is the real determinant combination
$$
 P=\tfrac12\log\det(\mathrm{rankAux})-\log\det(\mathrm{grenade}).
$$
The matrices are the source's regulated gauge and ghost matrices evaluated at the perturbed links. Fix a source unit color $b$ and a link in direction 1. For the external momentum label $j$ along axis 0, denote the source's two character directions by $\mathrm{relay}(-j)$ and $\mathrm{relay}(j)$, with that same link and color. The derivative $D^2P(0)$ extends complex bilinearly to these directions. Write $r_n(q)$ for the centered representative of the residue $q$ in $(-n/2,n/2]$. The finite-torus quantity computed here is
$$
 \widehat\alpha_n =
 -\frac{1}{2n^5}\operatorname{Re}
 \sum_{\substack{j,q\in\mathbb Z/n\mathbb Z\\\mathrm{external\ grid\ and\ Fourier\ residues}}}
 r_n(q)^2 e^{-2\pi i j q/n}
 D^2P(0)[\mathrm{relay}(-j),\mathrm{relay}(j)] .
$$
Here $n^{-4}$ divides the physical Hessian by the number of sites and $n^{-1}$ normalizes the axial Fourier transform. For either matrix $M$ in $P$, let $\partial_-$ and $\partial_+$ differentiate the two character legs. At zero background, the source's positivity supplies $M^{-1}$. Differentiating $M^{-1}M=1$ and $\partial_+\log\det M=\operatorname{tr}(M^{-1}\partial_+M)$ gives, in the indicated matrix order,
$$
 \partial_-\partial_+\log\det M=
 \operatorname{tr}\!\left(M^{-1}\partial_-\partial_+ M
 -M^{-1}(\partial_-M)M^{-1}(\partial_+M)\right).
$$
Compute this trace once in the gauge space and once in the ghost space. Half the gauge trace minus the ghost trace gives the summand's Hessian. [Source determinant](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Spectral/AuxReferences.lean#L46) · [Hessian on opposite modes](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/Fourier.lean#L430) · [Two-determinant trace identity](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Films/RankColor.lean#L97)

**Same determinant at every period.** Fix the outer parameters of October's `HorizCalc` and its simple gauge group. The theorem `common_hessian_supplier` chooses $D\ge0$ first. For each positive $L$ and each admissible period sequence $m_j\to\infty$, retain the original path bounds, attachment, metric strip, direct bound, floor at every period, and oath at each $m_j$. There then exist one joint symbol $F$, a width $\sigma>0$ and cap $K\ge0$ with
$$
 \begin{aligned}
 &\mathrm{Awards}\big(F,\mathrm{PoleTest}(1/L,m_j)\big)\quad\text{for every }j,\\
 &|F_{ii}(p,k)|\le K\qquad(|\operatorname{Im}p_\mu|,|\operatorname{Im}k_\mu|<\sigma),\\
 &\left|\mathrm{alphaPay}\, b\,(\mathrm{profitable}\ F)
       +G.\mathrm{slopeConstant}\log L\right|\le D .
 \end{aligned}
$$
Here $i$ is the link and color fixed above, $p,k$ are external and internal four-momenta, and $\mu$ ranges over the four Cartesian components. The suppressed path, metric and history arguments are explicit in the Lean statement. The proof in `FullPlanned.pouring` introduces odd $L$ to meet its downstream interface. Reassembling its `astronomy`, `gemF`, `HouseWord.done` and `absoluteGeode` steps proves these three conclusions also for even $L$. The full October iteration uses its own block-side hypotheses. [Kernel-checked supplier and Fourier identities](OctoberHessianGrid.lean) · [October supplier](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/FullPlanned.lean#L17)

**Two applications of Fourier orthogonality.** Let $c_{\ell,v}$ be the Fourier coefficients of the restriction $F_{ii}(t e_0,k)$ in the real angle $t$ and four internal angles $k$, with series convention $e^{i\ell t+ik\cdot v}$. Setting three external coordinates to zero sums all their Fourier modes. At side $n$, the internal grid retains $v\in n\mathbb Z^4$, and the external coefficient at residue $q$ retains $\ell\equiv q\bmod n$. The source's `polar_clock` gives half the real second derivative at $t=0$ of the Haar average over $k$. Calling this coefficient $\alpha$, we obtain
$$
 \widehat\alpha_n=-\tfrac12\operatorname{Re}
 \sum_{\substack{\ell\in\mathbb Z,\ v\in n\mathbb Z^4\\\mathrm{Fourier\ modes}}}
 r_n([\ell])^2 c_{\ell,v},\qquad
 \alpha=-\tfrac12\operatorname{Re}
 \sum_{\substack{\ell\in\mathbb Z\\\mathrm{external\ modes}}}\ell^2 c_{\ell,0}.
$$
The positive strip justifies both differentiations and every interchange below by absolute convergence. The Lean theorem `pole_test_alias` proves the external transform identity before weighting, for the physical $P$. In its statement the dummy transverse external grid coordinates each supply a multiplicity $n$, giving exactly the axial normalization above. [Original Taylor normalization](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean#L136)

The source also supplies a direct bound before the axial restriction. In `Vane.issues` take both width arguments equal to $\rho=\sigma/4$. There are eight angle coordinates, hence the sum of absolute joint coefficients weighted by the exponential of $\rho$ times their total integer length is bounded by $H=K[2(1+\rho)/\rho]^8$. Restricting to the axis can only decrease this weighted bound. The two error channels above have disjoint internal labels. Each erroneous weight difference is at most $\ell^2/2$, and its total length $x=|\ell|+|v|_1$, with $|v|_1$ the sum of the four absolute internal coordinates, is at least $n/2$. For $n\ge4/\rho$,
$$
 |\widehat\alpha_n-\alpha|\le\frac{H}{2}\sup_{x\ge n/2}x^2 e^{-\rho x}
 =\frac{Hn^2}{8}e^{-\rho n/2}.
$$
The derivative of $x^2 e^{-\rho x}$ has the sign of $2-\rho x$ for $x>0$. [October weighted Fourier estimate](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Laurent/Art.lean#L61)

**Error at the supplied strip width.** Put $z=e^{-\sigma}$. Shifting the five Fourier contours at widths smaller than $\sigma$ and tending to the open-strip width gives
$|c_{\ell,v}|\le K z^{|\ell|+|v|_1}$. Write $f=n/2-\lfloor n/2\rfloor$. The external loss in the second moment has the exact generating function
$$
 E_n(z)=\sum_{\substack{u\ge1\\\mathrm{positive\ external\ modes}}}
 (u^2-r_n([u])^2)z^u
 =\frac{2n z^{\lfloor n/2\rfloor+1}}{1-z^n}
 \left(\frac{1-f}{1-z}+\frac{z}{(1-z)^2}\right).
$$
Indeed $x^2-\operatorname{dist}(x,n\mathbb Z)^2$ vanishes for $0\le x\le n/2$, is continuous and piecewise linear, and its slope increases by $2n$ at every $(j+1/2)n$, $j=0,1,\ldots$. Summing each linear segment via its positive-part contribution gives the displayed identity for either parity of $n$. The unwrapped moment is $\sum_{u\ge1\,(\mathrm{positive\ modes})}u^2z^u=z(1+z)/(1-z)^3$. The nonzero internal windings contribute the fourth power of the one-dimensional geometric sum minus one. Consequently,
$$
 |\widehat\alpha_n-\alpha|\le
 K\left[E_n(z)+
 \left(\frac{z(1+z)}{(1-z)^3}-E_n(z)\right)
 \left(\left(\frac{1+z^n}{1-z^n}\right)^4-1\right)\right].
$$
The right-hand side tends to zero on the supplier's period sequence. The signed review computes both sums and gives zero-sample functions showing that the exponential rate and the external factor $n$ are necessary for the class of bounded strip-analytic symbols. The examples need only that analytic hypothesis. [Independent calculation and parity checks](finite_grid_review.md) · [Exact finite-grid tests](check_hessian_grid.py)

**Two Hessian values suffice.** Write $A_j=n^{-4}D^2P(0)[\mathrm{relay}(-j),\mathrm{relay}(j)]$ and $h=2\pi/n$. At the physical periods, October's `rank_positive` gives invertibility at the identity, and `pole_peaks` supplies analyticity of $P$ at zero. Symmetry of its complexified second derivative (`note_perm` with the two slots transposed) gives $A_{-1}=A_1$. For $n\ge2$ the error of the two-value formula satisfies
$$
 \left|\frac{\operatorname{Re}(A_1-A_0)}{h^2}-\alpha\right|
 \le \frac{K h^2}{\sigma^4}
 +\frac{K}{\sigma^2}
 \left[\left(\frac{1+e^{-\sigma n}}{1-e^{-\sigma n}}\right)^4-1\right].
$$
To prove this, let $B_n(t)$ and $B(t)$ be the normalized discrete and Haar averages of $F_{ii}(t e_0,k)$ over internal momentum $k$. Then $B_n(0)=A_0$, $B_n(\pm h)=A_{\pm1}$ and $\alpha=\operatorname{Re}B''(0)/2$. For each complex $t$ with $|\operatorname{Im}t|<\sigma$, the same internal contour shifts bound $|B_n(t)-B(t)|$ by $K$ times the bracket above. Cauchy's estimate about zero on disks of radius increasing to $\sigma$ bounds $|B_n''(0)-B''(0)|/2$ by that quantity divided by $\sigma^2$. Also $|B_n(t)|\le K$ throughout this strip, so on its entire real axis $|B_n^{(4)}(t)|\le 4!K/\sigma^4$. Taylor's formula with integral remainder on each of $[0,h]$ and $[-h,0]$ gives
$$
 \left|\frac{B_n(h)+B_n(-h)-2B_n(0)}{2h^2}
       -\frac{B_n''(0)}2\right|\le\frac{Kh^2}{\sigma^4}.
$$
The linear and cubic terms cancel. This bound needs just the zero-momentum Hessian and the first nonzero axial Hessian on each torus. [Analyticity of the physical determinant](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Spectral/AuxReferences.lean#L172) · [Complexified slot symmetry](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Infrastructure/Jets.lean#L352)

**Pure $SU(2)$ logarithmic slope.** In the October unit color metric $G.\mathrm{slopeConstant}=11/(3\pi^2)$. At fixed $L\ge2$ and fixed admissible data, take a period $n(L)$ on its sequence far enough that the error bound for the chosen estimator is at most one. For the full transform the common $D$ gives
$$
 \left|\frac{\widehat\alpha_{n(L)}}{\log L}+\frac{11}{3\pi^2}\right|
 \le \frac{D+1}{\log L}.
$$
The same inequality holds with $\widehat\alpha_{n(L)}$ replaced by $\operatorname{Re}(A_1-A_0)/h^2$ at the chosen period. Thus along any unbounded sequence of such block sides with the fixed outer parameters, the finite Hessians recover $-11/(3\pi^2)$ in the limit. The choice of $n(L)$ is made after the strip and cap at $L$ are supplied. The strip argument here chooses the period from the two supplied constants. The local momentum estimate below the Wilson starting-action discussion also covers $n=L$. Lean checks the residue identity, the physical opposite-frequency symmetry, the Taylor normalization, the two-value inner limit, and the diagonal limit with the source constant $-G.\mathrm{slopeConstant}$. The explicit error bounds for both estimators and the full-transform moment expansion are analytic deductions. [Source pole coefficient and normalization](README.md)

In particular, for the two-sample error at most one, the actual finite Hessians obey
$$
 \operatorname{Re}(A_1-A_0)\le h^2\left(D+1-\frac{11}{3\pi^2}\log L\right)<0
 \qquad\text{whenever }L>\exp\!\left(\frac{3\pi^2(D+1)}{11}\right).
$$


## Wilson starting action at every torus side

The block-side threshold can be chosen for one Wilson starting action *before* a period schedule is specified. In `wilson_startup_hessian_limit`, choose the source penalty $k>0$, correction $l\ge0$, and smoothing index $j\ge4$. October's `strong_bed` supplies a direct-coupling cap $\gamma>0$, a strip, a strictly positive quadratic floor and an upper bound. At the top history its diagonal is the identity at every period. For each allowed clip $p$ with $p.\mathrm{direct}\le\gamma$, `launch` now supplies one path record $R$ attached to that same metric. Its action and the Wilson energy have identical derivatives of orders $0,1,2,3,4$ at the zero link perturbation at **every** torus side. This claim uses the `SameJet` conclusion from the original source. The clip condition has a witness with direct coefficient $\gamma/2$, linear coefficient $\gamma/64$, and relaxation radius $1$. [October metric and positivity](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVExtension/Free/Theater.lean#L15) · [Wilson starting action](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Shape/Scaled.lean#L270)

For general fixed data, assume just one divergent sequence of admissible periods $s_i$. At index $i$ choose side $i+1$ whenever admissible, and choose $s_i$ otherwise. The resulting sequence diverges and contains every admissible $n$ at index $n-1$. October's common symbol on this sequence therefore records the exact determinant Hessian at every admissible side. For the Wilson starting action, every positive side is admissible. The number of colors is finite, so taking the maximum of their convergence thresholds gives one threshold for all colors.

Consequently there exists $N(L)\ge L$ such that for every $L_i\to\infty$, every sequence of torus sides $n_i$ eventually satisfying $n_i\ge N(L_i)$, and every sequence of unit basis color labels $b_i$,
$$
 \lim_{i\to\infty}
 \frac{\operatorname{Re}(A_1(L_i,n_i,b_i)-A_0(L_i,n_i,b_i))}
 {(2\pi/n_i)^2\log L_i}=-G.\mathrm{slopeConstant}.
$$
Here $A_j(L,n,b)$ is the normalized physical Hessian defined above at block side $L$, period $n$ and color $b$. In the proof $N(L)$ makes the two-value error at most one for all $n\ge N(L)$. The uniform source bound then leaves $(1+D)/\log L_i$, which tends to zero. The subsequent local loop-momentum estimate gives a uniform coefficient error $C(L/n)^2$ for $n\ge\max(2,L)$ on the Wilson starting record. [Equal-side estimate](uniform_hessian_locality.md) [Four Lean theorems](OctoberHessianLimit.lean) · [Independent scope review](hessian_limit_review.md)
