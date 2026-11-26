# Higher-point coefficients of the October centered trace

Independent AI scope review by OpenAI Codex for Li Botao, November 26, 2026.

The free scalar `OScale` is the degree-four label `square4`. Antisymmetry turns its $1/4$ sum over ordered axis pairs into $1/2$ times the sum of Wick squares over six positively oriented coordinate planes and all colors. Between distinct sites $x_i,x_j$, put $r_{ij}=\|x_i-x_j\|$. The field-strength covariance is color-diagonal. On the six planes its matrix is $\Lambda^2\mathrm{house}(x_i-x_j)/(\pi^2 r_{ij}^4)$, where `house` is the orthogonal reflection reversing the displacement and $\Lambda^2$ takes its action on two-forms. Each matrix entry in the positive-plane basis is the corresponding $2\times2$ minor. [Field label][scale] · [Normalization][square] · [Curvature covariance][house] · [Color diagonal][color]

The Wick rule pairs two distinguishable legs per site and forbids internal pairings. Every connected graph is therefore a cycle. For two sites there are two matchings, giving $2(1/2)^2\cdot6\dim\mathfrak g=3\dim\mathfrak g$, where $\mathfrak g$ is the gauge Lie algebra. For $n\ge3$, each unoriented cycle on the $n$ labeled sites has two choices per site for the leg assigned to the preceding neighbor. The $2^n$ matchings cancel the factors $(1/2)^n$. All edges of the cycle carry one common color. Writing $C$ for such a cycle and multiplying its matrices in traversal order, the connected moment (the cumulant) is
$$
\left\langle\prod_{i=1}^n\mathrm{OScale}(x_i)\right\rangle_{\!\mathrm{conn}}
=\frac{\dim\mathfrak g}{\pi^{2n}}
\sum_{\substack{C\\\mathrm{unoriented\ cycles\ through\ all\ sites}}}
\frac{\operatorname{tr}_{\Lambda^2\mathbb R^4}\!\left(\prod_{(i,j)\in C}^{\mathrm{traversal}}\Lambda^2\mathrm{house}(x_i-x_j)\right)}
{\prod_{(i,j)\in C}r_{ij}^4} .
$$
The matrices are symmetric, so reversal preserves the trace. The full moment is the sum of products over the connected components of the Wick graphs. This follows directly by grouping the matchings by their partition of the site labels. [Distinct legs, matchings and moments][wick] · [Separated polynomial evaluations][polynomial]

Let $*$ be the Hodge star of oriented Euclidean four-space on two-forms. The defining identity $\alpha\wedge *\beta=\langle\alpha,\beta\rangle\,\mathrm{vol}$ gives $*\Lambda^2 R=(\det R)\Lambda^2 R\,*$ for orthogonal $R$. Every nonzero displacement gives $\det\mathrm{house}=-1$. Conjugation by $*$ negates every odd cycle product, hence its trace vanishes. An odd number of sites forces an odd component in each graph; the one-site Wick mean also vanishes. Thus every odd full and connected moment is zero at all separated configurations.

For collinear sites all nonzero differences have the same reflection. Its square is the identity, so every even cycle has angular trace six. At positions $0,\ell e,2\ell e,3\ell e$, with $\|e\|=1$ and $\ell>0$, the three four-cycles have successive-distance products $3\ell^4,4\ell^4,12\ell^4$. The three partitions into pairs have products of pair distances $\ell^2,4\ell^2,3\ell^2$. For $SU(2)$ the exact values are
$$
\begin{aligned}
\pi^8\ell^{16}\left\langle\mathrm{OScale}^4\right\rangle_{\mathrm{conn}}
 &=18(3^{-4}+4^{-4}+12^{-4})=\frac{169}{576},\\
\pi^8\ell^{16}\left\langle\mathrm{OScale}^4\right\rangle
 &=\frac{169}{576}+81(1+4^{-8}+3^{-8})=\frac{431611297}{5308416}.
\end{aligned}
$$
The fourth powers here denote the four specified insertions. The connected fourth coefficient can have either sign. At $(0,0,0,0),(1,1,0,0),(0,2,1,0),(1,0,2,1)$ it is $-27443/(562605750\pi^8)$. Direct enumeration with rational arithmetic checks the $2,8,60,544$ allowed matchings for two through five sites, using the component covariance and explicit three-color sum. [Exact calculation](verify_higher_wick.py)

**Physical scaling.** Use the specific pure-gauge `Final` returned with `Trace.Target.Result` in `Nonperturbative.continuum_with_position_tests`. Its Gallery selects a further Scribe sequence from every positive null sequence. At its scales $r_k$, the pulled-back centered trace multiplied by $r_k^4\log(1/r_k)$ tends in the degree-four field space to $(4d_2/G.\mathrm{slopeConstant})\mathrm{OScale}=-\mathrm{OScale}$. This follows by multiplying Scribe's field limit by its clock limit. Applying `travels_jet` to these moving fields proves convergence in each fixed position-derivative order uniformly on compact subsets of the separated $n$-point configurations in the unselected table. The limit is the same on every such subsequence, giving the full $r\downarrow0$ limit. For the centered trace $\Theta$ this reads
$$
\lim_{r\downarrow0}[r^4\log(1/r)]^n
\left\langle\prod_{i=1}^n\Theta(r x_i)\right\rangle
=(-1)^n\left\langle\prod_{i=1}^n\mathrm{OScale}(x_i)\right\rangle .
$$
The cumulant follows by the finite partition formula. The full odd leading coefficient and all its separated shape derivatives vanish. [Constructed witness][final] · [Scale extraction][gallery] · [Clock and trace field][scribe] · [All-arity moving-field jets][jets] · [Sign and coupling normalization][slope]

The degree-zero OPE estimate compares every viewer to the unselected table on the same compact separated shapes. For a shape derivative of order $j$, the shared derivative plan raises the total field degree from $4n$ to $4n+j$ and dilation gives $r^j$. After normalization the difference for each fixed coordinate derivative is bounded by $2r^{1-\epsilon}\log^n(1/r)$ for $0<\epsilon<1$, eventually and uniformly across viewers, for the same representatives. For each viewer's own centering, expand the bounded change of its one-point value against the unit. A term deleting $k\ge1$ slots gains $[r^4\log(1/r)]^k$ relative to its bounded lower-point normalized correlation. Thus the same value and derivative limits hold across phases on these separated subsets. [Uniform degree-zero estimate][ope] · [Derivative plan][view] · [Derivative insertion][gradient] · [Uniform centering][center]

[scale]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Chart/Stage.lean#L48-L53
[square]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Foundation/Dilate.lean#L63-L69
[house]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/MAXWELL/House.lean#L19-L79
[color]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/STRESS_FLUX/Pairing.lean#L209-L230
[wick]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Maxwell/Wick.lean#L31-L133
[polynomial]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/STRESS_FLUX/FreeTests.lean#L17-L24
[final]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Nonperturbative/Continuum.lean#L40-L47
[gallery]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Chart/Line.lean#L41-L49
[scribe]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Chart/Time.lean#L52-L59
[jets]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/UV_STRESS/Focus.lean#L183-L196
[slope]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Chart/Nectar.lean#L60-L84
[ope]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Trace2/Transfer.lean#L112-L128
[view]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OPE/Eye/Views.lean#L30-L38
[gradient]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Euclid/Differential.lean#L118-L121
[center]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Trace2/Transfer.lean#L178-L182
