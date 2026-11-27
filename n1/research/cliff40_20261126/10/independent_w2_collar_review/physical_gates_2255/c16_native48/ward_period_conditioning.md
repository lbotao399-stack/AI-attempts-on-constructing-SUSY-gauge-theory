# Period-48 Ward conditioning, complete source budgets, and the mass-chart boundary

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
terminal_normalization agent. Date: 26 November 2026 UTC.
Task: [Cliff40-14 / Issue 148][issue], parent Issue 120; Wilson–Majorana
route, frozen gate C16. Input main:
\(\texttt{aac65b7e7e20d09d761487254c62fb962c06301c}\).
Exclusive output: \(\texttt{14/ward_period/}\).
Separate internal AI scope review is recorded outside this author proof.

**New finite result.** The unchanged complete PR81/PR163 reference expression
at \(N=48\) has a unique simple Ward root, explicit rational denominator,
endpoint and first-derivative margins, and explicit complete density/source
error allowances. The period meets the two divisibility requirements.
Direct insertion of this root in the existing small mass chart fails.
The quantitative coupling-direction estimate below supplies one conditional
mass-continuity input to coupled shooting.

**Analytic input is separate.** PR81 supplies the fixed-period, normalized
six-channel \(C^1\) limit for the original compact Wilson measure, including
the full flat-holonomy/central/core/complement analysis. Its use at that scope
has a separate internal AI source review; it is an imported analytic theorem,
not a conclusion of the executable calculation. Combined with the new finite
margins, it gives an original Wilson root for every sufficiently small fixed
positive coupling at \(N=48\). No quantitative coupling threshold is inferred.
For a general effective density or blocked history, the complete comparison
in section 4 remains an explicit intake condition. The all-compact physical
normalization and first fine-block gap in section 8 are separate imported
theorems.

## 1. Original model, sources and inherited reference expression

Use the original unfluxed \(N^4\) torus with periodic compact \(SU(2)\) gauge
links, periodic spatial fermions and antiperiodic temporal fermions.
The canonical original action and orientation are
\[
 S_{\rm total}=\frac{S_W}{g^2}+\frac12\lambda^TC D_W(m)\lambda,
 \qquad
 S_W=2\sum_p(2-\operatorname{tr}_{\mathbf2}U_p),
 \qquad
 \beta=\frac4{g^2},\qquad d_C\lambda=\frac{d\lambda}{\operatorname{Pf}(C)}.
 \tag{1}
\]
All four spin positions and three adjoint colours are kept at every site.
The physical Wilson matrix, clover and spinor insertions are precisely those
of [the full finite Ward identity, equations (1)–(22)][ward]:
\[
\begin{aligned}
 D_W(m)&=m+4-\frac12\sum_{\mu=0}^3
 [(1-\gamma_\mu)T_\mu+(1+\gamma_\mu)T_\mu^\dagger],\\
 \chi&=\gamma(F)\lambda,\qquad
 S_0=\gamma(F)\gamma_0\lambda,\qquad
 T_0=\sum_{i=1}^3\gamma_iF_{0i}\lambda.
\end{aligned}
\tag{2}
\]
Here each temporal shift includes the antiperiodic seam sign, and the clover
contains all four based leaves in each of its six oriented planes.
The symbol \(T_0\) for the mixing insertion in the second line has the
inherited current meaning; the shift operators in the first line act on
the full field. No field is selected or discarded.

For \(3\mid N\), at separation \(t=N/3\), retain the original two scalar
contractions of the full spinor correlations:
\[
\begin{aligned}
 c_i&=\ell_i\langle\chi_t\chi(0)\rangle,\qquad
 \tau_i=\ell_i\langle(\partial_0^cT_0)_t\chi(0)\rangle,\qquad
 s_i=\ell_i\langle(\partial_0^cS_0)_t\chi(0)\rangle,\\
 \ell_1(G)&=\operatorname{tr}(CG),\qquad
 \ell_2(G)=\operatorname{tr}(C\gamma_0G),\\
 c_i^*&=\frac{N^4}{g^2}c_i,\qquad
 \tau_i^*=\frac{N^5}{g^2}\tau_i,\qquad
 s_i^*=\frac{N^5}{g^2}s_i,\\
 D^*&=c_1^*\tau_2^*-c_2^*\tau_1^*,\qquad
 H^*=s_2^*\tau_1^*-s_1^*\tau_2^*,\qquad
 \mathfrak m=\frac{H^*}{ND^*}.
\end{aligned}
\tag{3}
\]
The spatial slice sum is part of each first insertion. The difference
\(\partial_0^c\) is the half forward-minus-backward difference.
The six coefficients in (3) are the existing scalar mass condition,
extracted from the complete original source functional. That complete
functional, including all other coefficients, remains in the comparison
and normalization arguments below.

The limiting reference formula is [PR81, equation (4)][pr81]. Its spatial
sum is over every original lattice momentum; its temporal factors are the
exact finite periodic boson and antiperiodic Wilson pole sums. It includes
the spatial-zero clover contribution \(-2/N\) in the three electric planes
and \(+1/N\) in the three magnetic planes. The fermionic factors at that
momentum contain both powers of \(1+m\), with denominator
\(2[(1+m)^N+1]\). These terms are not removed as harmonic or contact errors.
The separated differences are computed from their values at \(t-1\) and
\(t+1\), not from a replacement derivative.

The numerical reference in sections 2–3 means this full finite expression
as given by PR81 and the byte-pinned PR163 program. Identifying it with the
actual compact-measure weak-coupling limit is the analytic premise separated
above. PR81's qualitative sufficiently-large-period family and PR163's
\(N=42\) bracket are inherited results, not new claims here.
PR164 supplies the analytic derivatives of the exact pole expression.

## 2. Outward interval calculation at \(N=48\)

The entire original mass cap is one interval:
\[
 N=48,\qquad V=48^4=5308416,\qquad t=16,\qquad
 -\frac1{2592}\le m\le\frac1{2592}.
 \tag{4}
\]
The interval is not inferred from a sampled mass mesh. At every nonzero
spatial momentum, the exact rational, square-root and integer-power
derivatives of PR164 are evaluated on this whole interval. Its symbolic
differentiation identities are checked before numerical evaluation.
The spatial zero momentum is differentiated through its exact powers of
\(1+m\).

Sines and cosines use the inherited rational Machin enclosure for \(\pi\),
degree-63 Taylor polynomials, and the explicit remainder
\(4^{64}/64!\). Both interval endpoints are rounded outward by mpmath
interval arithmetic at 32 decimal digits. The certificate also records
their exact dyadic rational values; no displayed decimal is a proof premise.

There are \(2925\) signed-permutation representatives of the \(48^3\)
spatial grid, including its zero representative. Their exact multiplicities
sum to \(110592\). All \(2924\) nonzero representatives contribute.
All temporal momenta are retained through the exact finite pole sums,
including their two images. The six channel contractions use the complete
four-dimensional Clifford matrices and their exact integer traces.

The resulting strict rational bounds are
\[
\begin{array}{c|c}
\text{quantity on the whole mass cap}&\text{certified bound}\\ \hline
D^*&7506<D^*<8615\\
H^*&|H^*|<2047\\
\partial_mD^*&|\partial_mD^*|<62152\\
\partial_mH^*&237905<\partial_mH^*<548518\\
c_i^*,\tau_i^*,s_i^*&\text{each absolute value}<203\\
\partial_mc_i^*,\partial_m\tau_i^*,\partial_ms_i^*
 &\text{each absolute value}<2497 .
\end{array}
\tag{5}
\]
The certificate records every one of the six channel intervals and every
first derivative, in addition to the determinant intervals.

Independent value-only calls to the unmodified PR163 routine give
\[
\begin{aligned}
-91&<H^*(-1/2592)<-90,\\
59&<H^*(0)<60,\\
209&<H^*(1/2592)<210.
\end{aligned}
\tag{6}
\]
They retain the same complete finite sums; the zero-mass call is not a
replacement for either endpoint.

## 3. Exact reference root, slope and divisibility

From (5),
\[
\begin{aligned}
\partial_m\frac{H^*}{48D^*}
&=\frac{(\partial_mH^*)D^*-H^*\partial_mD^*}{48(D^*)^2}\\
&>
\frac{237905\cdot7506-2047\cdot62152}{48\cdot8615^2}\\
&=\frac{829244893}{1781237400}>\frac9{20}.
\end{aligned}
\tag{7}
\]
The numerator is strictly increasing, and (6) supplies opposite signs at
\(-1/2592\) and zero. Thus exactly one reference root lies in that interval,
and there is no second root elsewhere on the original cap.
The quotient is well defined throughout the cap.

The finite divisor checks are
\[
4\mid48,\qquad3\mid48,\qquad 48/3=16.
\tag{8}
\]
The first requirement is the exact \(\texttt{Schedule.period_four}\) field
of the [pinned October scale definition][scale]. The second is the original
Ward separation and bare ratio-three blocking requirement.
Odd integer ratios preserve the first divisor; starting with 48 preserves
both divisors in each finer period \(48\prod_jL_j\).
The earlier \(N=42\) reference satisfies the second divisor and fails the
first.

Equation (8) establishes **period divisibility only**. It does not establish
the October calendar's size floors, geometric patch conditions, final
physical period, \(\mathrm{Fits}\) predicates, or an actual admitted sequence
of scales.

The upper derivative bound and positive value in (5)–(6) also give
\[
 \frac{59}{548518}<|m_{*,0}|<\frac{60}{237905}.
 \tag{9}
\]
For example, integrate \(\partial_mH^*\) from its zero to zero mass.
The notation \(m_{*,0}\) identifies the root of the reference expression.

## 4. Complete \(C^1\) intake and finite positive coupling

Assume the six actual normalized scaled coefficients, with their complete
mass derivatives, differ from the reference in (3) by at most
\[
\frac1{20}\quad\text{in value},\qquad
1\quad\text{in first mass derivative},
\tag{10}
\]
uniformly on the whole cap (4). They must be the original signed physical
coefficients. A bound on unnormalized numerators without their physical
normalizer is not (10). For an exactly blocked density the insertion is the
complete transported original source dictionary, with all contacts.

The value error of either two-product determinant is at most
\[
4\cdot203\cdot\frac1{20}
  +2\left(\frac1{20}\right)^2=\frac{8121}{200}.
\tag{11}
\]
Each differentiated determinant contains four products, so its derivative
error is at most
\[
4\cdot203\cdot1+4\cdot2497\cdot\frac1{20}
  +4\cdot\frac1{20}\cdot1=\frac{6558}{5}.
\tag{12}
\]
All actual quantities consequently obey
\[
\begin{aligned}
D^*&>\frac{1493079}{200},&
D^*&<\frac{1731121}{200},\\
H^*(-1/2592)&<-\frac{9879}{200},&
H^*(0)&>\frac{3679}{200},\\
|H^*|&<\frac{417521}{200},&
|\partial_mD^*|&<\frac{317318}{5},\\
\partial_mH^*&>\frac{1182967}{5}.
\end{aligned}
\tag{13}
\]
Its original mass quotient therefore has the explicit slope
\[
\begin{aligned}
\partial_m\mathfrak m
&>
\frac{(237905-6558/5)(7506-8121/200)
       -(2047+8121/200)(62152+6558/5)}
 {48(8615+8121/200)^2}\\
&=\frac{79309527025}{174569703882}>\frac25.
\end{aligned}
\tag{14}
\]
The same endpoint and monotonicity argument proves exactly one simple actual
root on the entire cap, lying strictly between \(-1/2592\) and zero.

The imported PR81 theorem states that, at each fixed allowed \(N\), the actual six
normalized coefficients and their first derivatives converge uniformly to
the reference as \(g\downarrow0\). At that reviewed full compact-measure scope,
it supplies (10) at \(N=48\) for every \(0<g<g_{48}\), for some \(g_{48}>0\).
This qualitative existence of an original interacting Wilson root is obtained
by combining the imported limit with (5)–(7). The present arithmetic supplies no
quantitative coupling threshold and no uniformity as \(N\) grows.
It does not upgrade fixed-bare derivatives to fixed-output derivatives.

For every positive \(g\) the original finite compact integrals are analytic
locally in \(m,g\), using their polynomial Berezin coefficients before gauge
integration. The physical normalization is strictly positive by the imported
transfer theorem. On any connected positive-coupling interval where (10)
holds, the implicit function theorem and uniqueness give a single
real-analytic mass branch. The same conclusion for a general effective factor
requires analytic parameter dependence and its actual admission. Jointly
\(C^1\) factors with the stated bounds give a \(C^1\) branch.

## 5. Quantitative root stability

The exact reference and actual numerator differ by at most (11).
At the reference root the actual numerator has that same bound.
Integrating the actual derivative floor in (13) yields
\[
 |m_*-m_{*,0}|
 \le\frac{8121/200}{1182967/5}
 =\frac{8121}{47318680}.
 \tag{15}
\]
This comparison is with the same bare mass coordinate.

Consider two complete functionals satisfying (10). Every actual scaled
channel has modulus less than \(203+1/20=4061/20\).
If their six scaled channel values differ by at most
\(\varepsilon_{\rm amp}\), subtracting the two products of the numerator
bounds its difference by
\[
4\frac{4061}{20}\varepsilon_{\rm amp}
=\frac{4061}{5}\varepsilon_{\rm amp}.
\]
The derivative bound in (13) gives
\[
 |m_*(u)-m_*(v)|
 \le\frac{4061}{1182967}\varepsilon_{\rm amp}.
 \tag{16}
\]
The notation \(u,v\) here labels complete density/source data, as in the
existing terminal graph theorem. All other mass channels, interaction
degrees and source coefficients stay in those data.

## 6. A sufficient complete density-and-source budget

This section is a **numerical specialization** of the already proved
[complete norm comparison, equations (2)–(17)][comparison]. It is not a new
proof of that comparison theorem.

Use either its frozen exterior-decomposition norm or its canonical
companion, consistently, at internal fermion radius \(h=2\) and the original
positive external-source radii. Retain its complete, mass-independent
reference dictionary \(Q_0\), its norm bound \(B_{\rm source}\), and the
common radius \(\rho>0\) of its sixteen displayed Ward source tags. All other
original tags and composite contacts stay in \(Q_0\), with their own norm
costs. The exact perturbed integrand is the original density (1) times
\(R(U,\lambda;\eta)Q_0(U,\lambda;\eta)\). Its physical normalized source
functional is
\[
 \frac{\langle R(\eta)Q_0(\eta)\rangle_m}
      {\langle R(0)\rangle_m}.
 \tag{17}
\]
Every reference change, compensating quadratic, source shift and source
contact belongs to this exact product identity. Only a recorded common
source-independent scalar may cancel.

At (4), the inherited physical-integration and derivative constants are
\[
\begin{aligned}
A_{\rm terminal}
 &=\left(\frac{20735}{2591}\right)^{31850496},\\
6V\left(\frac1{m_-+8}+\frac1{1+m_-}\right)
 &=\frac{1925712583852032}{53724385},
 \qquad m_-=-\frac1{2592}.
\end{aligned}
\tag{18}
\]
The signed physical partition satisfies
\(Z_m\ge(1+m)^{6V}Z_{\rm gauge}>0\); it is not normalized by an
unknown signed quantity in order to manufacture a small perturbation.

Let the complete uniform budgets be
\(\|R-1\|\le r\), \(\|\partial_mR\|\le w\).
If \(A_{\rm terminal}r\le1/2\), the inherited whole-polynomial estimates imply
\[
\begin{aligned}
\left\|\frac{\langle RQ_0\rangle}{\langle R(0)\rangle}
             -\langle Q_0\rangle\right\|_\rho
&\le2A_{\rm terminal}(1+A_{\rm terminal})B_{\rm source}r,\\
\left\|\partial_m\left[
\frac{\langle RQ_0\rangle}{\langle R(0)\rangle}
             -\langle Q_0\rangle\right]\right\|_\rho
&\le4A_{\rm terminal}B_{\rm source}\left[
 \frac{1925712583852032}{53724385}
 r(1+2A_{\rm terminal})+(1+A_{\rm terminal})w\right].
\end{aligned}
\tag{19}
\]
In particular \(|\langle R(0)\rangle-1|\le1/2\).
If this empty coefficient is real, it is positive.
Reality of the complete Ward amplitudes is also required for the root theorem.

Suppose the actual unperturbed Wilson functional at a fixed positive
\(g\le1\) already satisfies half of (10), namely \(1/40\) in scaled value
and \(1/2\) in scaled derivative. Every original scalar contraction costs
at most \(\rho^{-2}\) times the full external coefficient norm, with no
extra spin dimension factor. The largest rescaling in (3) is
\(48^5/g^2=254803968/g^2\). Thus the following sufficient bounds supply
the other half:
\[
\begin{aligned}
r\le\min\Bigg\{&
 \frac1{2A_{\rm terminal}},\
 \frac{g^2\rho^2}
 {80\cdot254803968\,A_{\rm terminal}(1+A_{\rm terminal})B_{\rm source}},\\
&\frac{g^2\rho^2}
 {16\cdot254803968\,A_{\rm terminal}B_{\rm source}
 (1925712583852032/53724385)(1+2A_{\rm terminal})}
\Bigg\},\\
w&\le
 \frac{g^2\rho^2}
 {16\cdot254803968\,A_{\rm terminal}B_{\rm source}
          (1+A_{\rm terminal})}.
\end{aligned}
\tag{20}
\]
All quantities are positive at fixed \(g>0\) and finite prescribed source
norm. No limit of the large constant in (18) is being taken.

For two factors in this class, the inherited complete quotient difference
bound and (16) give
\[
\begin{aligned}
|m_*(R)-m_*(\widetilde R)|
\le{}&\frac{4061}{1182967}
 \frac{254803968}{g^2\rho^2}
 \frac{A_{\rm terminal}(1+A_{\rm terminal})B_{\rm source}}
      {(1-A_{\rm terminal}r)^2}
 \|R-\widetilde R\|.
\end{aligned}
\tag{21}
\]
For \(R=e^{u_m}\), retain
\(r=e^v-1\), \(w=e^v\sup\|\partial_mu_m\|\), and the additional
factor \(e^v\) in the interaction Lipschitz bound. The entire source-dependent
interaction belongs to \(u_m\). A rooted interaction norm must first pay
the original conversion
\[
\|u_m\|\le\|u_m(\varnothing)\|+V\|u_m\|_{\rm rooted},
\tag{22}
\]
and the same conversion for derivatives and differences.
Source-only contacts in the empty support are not vacuum scalars.
These costs are finite-volume costs, not a depth-uniform estimate.

## 7. A quantitative coupling derivative for the admitted mass branch

This calculation uses exactly the action normalization (1). There are \(6V\)
plaquettes, each contributing between zero and eight to \(S_W\). Hence
\[
 0\le S_W\le48V,\qquad
 \left|\frac{S_W}{4}-6V\right|\le6V.
 \tag{23}
\]
For any complete polynomial \(F\), at fixed canonical mass and fixed
original source dictionary,
\[
 \partial_\beta\langle F\rangle
 =\langle\partial_\beta F\rangle
  -\left\langle\left(\frac{S_W}{4}-6V\right)F\right\rangle
  +\left\langle\frac{S_W}{4}-6V\right\rangle\langle F\rangle.
 \tag{24}
\]
This is a signed physical covariance identity, not a positive background
probability estimate. The inherited complete integration bound gives
\[
 \|\partial_\beta\langle F\rangle\|_\rho
 \le A_{\rm terminal}\|\partial_\beta F\|
   +6V A_{\rm terminal}(1+A_{\rm terminal})\|F\|.
 \tag{25}
\]

Let \(Q_0\) be independent of \(\beta\), as the original canonical Ward
dictionary is. Assume that the complete factors are jointly \(C^1\) in the
displayed mass and coupling coordinates, and that
\(\|\partial_\beta R\|\le w_\beta\) on a compact
positive-coupling parameter interval satisfying the same intake.
All other explicit coupling dependence must stay in \(R\).
Differentiate (17), and use
\(\partial_\beta\langle1\rangle=0\) before estimating its denominator.
The numerator derivative costs at most
\[
 A_{\rm terminal}B_{\rm source}w_\beta
 +6V A_{\rm terminal}(1+A_{\rm terminal})(1+r)B_{\rm source},
\]
and the denominator derivative costs at most
\[
 A_{\rm terminal}w_\beta+
 6V A_{\rm terminal}(1+A_{\rm terminal})r.
\]
The exact quotient rule therefore yields
\[
 \left\|\partial_\beta
 \frac{\langle RQ_0\rangle}{\langle R(0)\rangle}\right\|_\rho
 \le
 \frac{A_{\rm terminal}(1+A_{\rm terminal})B_{\rm source}}
      {(1-A_{\rm terminal}r)^2}
       [\,6V(1+r)+w_\beta\,].
 \tag{26}
\]
If a prescribed \(Q_0\) is coupling dependent, add
\(A_{\rm terminal}(1+r)\|\partial_\beta Q_0\|/
(1-A_{\rm terminal}r)\); its derivative cannot be omitted.

The explicit factor \(g^{-2}=\beta/4\) in (3) is also differentiated.
For each scaled channel subtract its explicit value divided by \(\beta\).
The remaining derivative is bounded by
\[
 \frac{\beta\,254803968}{4\rho^2}
 \frac{A_{\rm terminal}(1+A_{\rm terminal})B_{\rm source}}
      {(1-A_{\rm terminal}r)^2}
       [\,6V(1+r)+w_\beta\,].
 \tag{27}
\]
At a root, the two explicit scaling derivatives of the numerator add
\(2H^*/\beta=0\). Implicit differentiation and (13) consequently prove
\[
\boxed{\begin{aligned}
|\partial_\beta m_*|
\le{}&\frac{4061}{1182967}
 \frac{\beta\,254803968}{4\rho^2}
 \frac{A_{\rm terminal}(1+A_{\rm terminal})B_{\rm source}}
      {(1-A_{\rm terminal}r)^2}
       [\,6V(1+r)+w_\beta\,].
\end{aligned}}
\tag{28}
\]
On a compact \(\beta\)-interval, replace \(\beta\) by its upper endpoint
and use the actual uniform bounds for all the other quantities.
Integrating (28) gives an explicit Lipschitz modulus for this one mass
branch. This supplies no endpoint orientation for the coupling or
wavefunction coordinate and no simultaneous tuned trajectory.

## 8. A common bare interval: physical normalization and the first block

The small mass-chart failure in section 9 does not mean the original bare
Wilson fine inverse is singular. The existing all-compact
[ratio-three fine theorem, equations (4)–(8)][finegap] proves
\[
\begin{aligned}
\|\psi\|^2
 &\le648\sum_\mu\|(T_\mu-1)\psi\|^2+\|Q\psi\|^2,\\
\operatorname{Re}[D_W(m)+Q^\dagger Q]
 &\ge\left(\frac1{1296}+m\right)I
 \ge\frac1{2592}I,\\
\|(D_W+Q^\dagger Q)^{-1}\|,\ 
\|(D_W^\dagger+Q^\dagger Q)^{-1}\|
 &\le2592.
\end{aligned}
\tag{29}
\]
Every compact gauge configuration is covered on the entire cap (4).
All 81 cell spinors occur in \(Q\). Its transports preserve the original
thermal signs. The original thermal partition also has the inherited
[positive-transfer lower bound][transfer],
\[
 Z_m\ge(1+m)^{6V}Z_{\rm gauge}>0.
 \tag{30}
\]
These statements hold independently of the perturbed root intake.

One may intersect the complete-factor domain (20) with [PR157,
equations (38)–(40)][terminal]. For \(R=e^{-W}\), require the zero-source
part of \(W\) to have zero scalar coefficient and impose
\[
 \sup_U\sum_I |W_I(U)|
 \left(\frac{2592}{20737}\right)^{|I|/2}
 \le\log\left[1+\frac12
       \left(\frac{2591}{20737}\right)^{31850496}\right].
 \tag{31}
\]
The label \(I\) runs over every original Grassmann coefficient, with the
inherited complete norm; no degree is cut off.
The same real oriented physical integral then satisfies
\[
 Z_{m,W}\ge\frac12
       \left(\frac{2591}{2592}\right)^{31850496}Z_{\rm gauge}>0.
 \tag{32}
\]
For the full original source exponential with complete norm at the same
internal radius bounded by \(M_p\), the inherited all-source bound is
\[
 \left\|\frac{Z_{m,W}(\eta)}{Z_{m,W}(0)}\right\|_{\rm src}
 \le2\left(\frac{20737}{2591}\right)^{31850496}e^{M_p}.
 \tag{33}
\]
The identical \(Z_{\rm gauge}\) cancels only in this ratio. It has not
been set to one in (30) or (32). Any accumulated source-independent
scalar multiplies these raw integrals by its exactly recorded factor.
In the original hopping variables this includes
\((2\kappa)^{6V}\), with \(\kappa=[2(m+4)]^{-1}\), and every original
hopping source row has its \((2\kappa)^{-1/2}\) factor.

This intersection is nonempty as a class of complete endpoint data on the
original fields. It contains the unperturbed Wilson density, which already
has a nontrivial gauge–gluino interaction for positive \(g\).
It also contains nonzero real gauge-invariant quartic factors. For example,
with the original local mass bilinear, take
\[
 W=\varepsilon\sum_x
 \left(\frac12\lambda_x^TC\lambda_x\right)^2.
 \tag{34}
\]
In the canonical \(h=2\) norm,
\(\|\frac12\lambda_x^TC\lambda_x\|\le24\sqrt{12}\), so
\(\|W\|\le6912V|\varepsilon|\). Choose a nonzero real
\(\varepsilon\) with
\[
6912V|\varepsilon|
\le\frac12\min\left\{
 \log(1+r),\
 \log\left[1+\frac12
   \left(\frac{2591}{20737}\right)^{31850496}\right]\right\},
\tag{35}
\]
where \(r>0\) is any allowed budget in (20). Then
\(\|e^{-W}-1\|\le r\), \(\partial_mR=0\), and (31) holds because its
internal radius is smaller than two. The local bilinear is a nondegenerate
two-form on twelve generators, so its square is nonzero; its adjoint-colour
contraction is gauge invariant. Its reality is the same charge/quaternionic
reality as the original mass term.

Example (34) demonstrates a nonempty effective endpoint class. It is not
asserted to be the generated interaction of an original Wilson history or
a change to that regulator. The root part of this common class additionally
requires the actual Wilson comparison in section 6.

At the first bare block, the coarse period is \(16\).
The exact [complete source identity, equations (3)–(6)][blocking] uses
\[
 L=D_W+Q^\dagger Q,\qquad G=L^{-1},\qquad D'=3-3QGQ^\dagger
\]
and retains the scalar
\(3^{-6V_c}\operatorname{Pf}(CL)/\operatorname{Pf}(C)\).
For every original linear source matrix \(F\), it reads
\[
\begin{aligned}
&\int d_C\lambda\,K(\chi,\lambda;U)
 e^{-\lambda^TCD_W\lambda/2+\eta^TF\lambda}\\
&\quad=
3^{-6V_c}\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}(C)}
\exp\left[-\frac12\chi^TCD'\chi+
 \sqrt3\,\eta^TFGQ^\dagger\chi
 -\frac12\eta^TFGC^{-1}F^T\eta\right].
\end{aligned}
\tag{36}
\]
All original source tags are on the left. With a nonconstant full factor
\(R\), multiply before integrating and retain its entire shifted conditional
Gaussian expectation; (36) does not make that factor Gaussian.
This is an exact first integration with a gapped fine reference, not
admission to the next conditional gauge/source norm. In particular, \(D'\)
is not replaced by bare \(D_W\), and the transported Ward insertion is not
replaced by a new bare Ward prescription on the period-16 lattice.

## 9. Failure of direct insertion in the existing smaller mass chart

The existing [terminal graph interface, equations (20)–(24)][root_stability]
uses the complete blocked free reference, \(L=3^k\ge3\), and
\[
 r_m=\frac1{2^{20}\pi^2},\qquad
 R\le\frac{r_m}{2L},\qquad J\subset[-R,R],
 \tag{37}
\]
as part of its stronger sufficient chart hypotheses.
Its section 5 explicitly requires a complete comparison between the original
Wilson reference and depth-dependent \(D_b\), with all transported sources.

If the period-48 root is inserted directly in that **unchanged** bare mass
coordinate, (9) contradicts this sufficient radius:
\[
 |m_{*,0}|>\frac{59}{548518}
 >\frac1{6\cdot2^{20}}
 >\frac1{6\cdot2^{20}\pi^2}
 \ge\frac{r_m}{2L}\ge R.
 \tag{38}
\]
The middle rational comparison is exact; \(\pi^2>1\) supplies the next
strict inequality. Thus the new finite reference does not by itself fill
that existing terminal graph interface.

This is a failure of direct use of a stated sufficient chart, not an
intrinsic singularity or an impossibility theorem for another chart.
A newly proved re-centred or enlarged chart must keep its full opposite
quadratic compensation, physical mass dictionary and source derivative.
The bare gap (29) concerns a different, explicitly identified operator.
It neither repairs nor contradicts the complete depth-dependent chart
comparison required in (37).

For the actual unperturbed Wilson root, the same exclusion follows on any
admitted positive-coupling interval where its reference-root displacement
is smaller than \(59/(2\cdot548518)\). The imported PR81 \(C^1\) convergence
enforces that at sufficiently small positive coupling.
The larger unconditional perturbation allowance (20) alone does not enforce
that sharpened displacement. This distinction is retained.

## 10. Executed evidence and unresolved estimates

The verifier checks the exact source hashes before importing either upstream
program. Its optional instrumentation changes only returned diagnostic
variables, leaving the inherited arithmetic and all summands unchanged.
It records complete channel and derivative intervals, full signed-permutation
multiplicities, the endpoint replay, exact rational margins, source-norm
budget algebra, the coupling-response quotient algebra, and the chart
obstruction. It includes controls rejecting period 42 for four-divisibility
and rejecting a direct N48-to-small-chart claim. No Lean build or theorem
declaration is performed.

Numerical positive-coupling error bounds, an actual complete blocked output satisfying
(20), the full coefficient-to-Ward defect estimate, calendar geometry, the
coupling/wavefunction reset, and the unchanged two-parameter C16 criterion
remain separate obligations. The scalar mass root does not control all
supersymmetry-breaking coefficients.

**Signed:** ChatGPT, GPT-6 Astra Pro, terminal_normalization agent,
under Li Botao.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/148
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
[pr81]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md
[scale]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Scale.lean
[comparison]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage41_ward_20261124/sources/canonical_norm_ward_comparison.md
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md
[finegap]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/fine/gap_and_locality.md
[blocking]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/exact_blocking.md
[terminal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/18/terminal_normalization.md
[root_stability]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage41_ward_20261124/mass/terminal_ward_root_stability.md
