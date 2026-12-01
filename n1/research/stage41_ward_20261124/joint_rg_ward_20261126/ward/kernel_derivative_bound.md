# A uniform derivative bound for the actual complete Majorana block

**26 November 2026.** Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `ward_audit`. Continuation of
[Issue 104](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/104),
with C15/E07 interfaces and parent Issues 72/119. The new result is the
explicit constant \(16\) for one original-link derivative of the
**fermionic kernel operator**, directly in both the C10 decomposition
norm and the complete coefficient value norm, plus a C10
odd-variation insertion budget. It is not a bound for a differentiated physical conditional
gauge law or a proof of renormalization group closure.

## 1. Exact direction and normalization of the operator

The physical kernel and coisometry are inherited from
[main, exact blocking, sections 1--3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/exact_blocking.md).
On each \(3^4\) cell, \(Q\) contains every fine spinor with weight
\(1/9\), transported along the fixed increasing-coordinate forest.
It is spin independent and retains all three adjoint colors.
The kernel is exactly

\[
K(\chi,\lambda;U)
=3^{-6V_c}
\exp\!\left[-\frac32
 \left(\chi-\frac{Q\lambda}{\sqrt3}\right)^TC
 \left(\chi-\frac{Q\lambda}{\sqrt3}\right)\right].
\tag{1}
\]

Use the complete C10 exterior-decomposition norm with \(h=2\) and
the prescribed positive external-source radii. It includes every
Grassmann degree, including zero, and the full compact gauge supremum.
Its reference is

\[
d\gamma_0(\lambda)=2^{-6V_f}d_C\lambda\,e^{-\lambda^TC\lambda}.
\tag{2}
\]

Following [the exact reference-transport theorem, equations (5)--(8)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage35_followup_20261124/kernel_normalization/exact_reference_transport.md),
write \(\mathbb E_Q F\) for the conditional reference Gaussian applied
to the **entire** fine relative-density polynomial \(F\):

\[
\begin{aligned}
\mathbb E_Q F(\chi,\eta)
&=\frac{\displaystyle\int d\gamma_0(\lambda)\,
                 K(\chi,\lambda;U)F(\lambda,\eta)}
        {\displaystyle2^{-6V_c}e^{-\chi^TC\chi}}\\
&=\mathbb E_\zeta
 F\!\left(\frac{Q^T\chi}{\sqrt3}+\zeta,\eta\right),\\
\mathbb E(\zeta\zeta^T)
&=\left(\frac12\mathbf1-\frac16Q^TQ\right)C^{-1}.
\end{aligned}
\tag{3}
\]

This maps fine **relative densities** to coarse relative densities.
It is not a physical conditional expectation obtained by dividing
by a background Pfaffian. The denominator in (3) is the fixed
normalized coarse contact reference; its Grassmann exponential has
an exact terminating inverse. The entire physical action,
interactions, source contacts, and spectators are in \(F\).
Subsequent integration against the actual positive backward reference
gauge law is a contraction, but its derivative is not part of (3).

## 2. The new \(16\) bound

Let \(X_{e,a}\) be the source's original left-link derivative
\(U_e\mapsto e^{tT_a}U_e\), \(T_a=-i\sigma_a/2\). For the
**kernel-only** derivative hold \(F(U,\lambda,\eta)\) at its real
base gauge field while differentiating \(Q\) in (3). Then

\[
\boxed{
\left\|
\left.\frac{d}{dt}\mathbb E_{Q(e^{tT_a}U_e)}F
\right|_{t=0}
\right\|_{2,\rho}
\le16\,\|F\|_{2,\rho}.
}
\tag{4}
\]

The constant is independent of the number of fine or coarse sites,
the mass, the coupling, and the real compact background. No physical
Dirac inverse or small-field assumption occurs. If the link is absent
from every averaging path, the derivative is zero. Otherwise its
kernel dependence is confined to its one averaging cell.

### Holomorphic proof with all Gaussian contacts retained

Complexify only the displayed link. A path uses that original link
at most once. Its affected adjoint transport is a product of
unitary real-background factors and \(e^{t\,\operatorname{ad}T_a}\),
or its inverse. Since \(\|\operatorname{ad}T_a\|=1\), the \(81\)
row weights and Cauchy--Schwarz give, for \(|t|\le r\),

\[
\|Q(t)\|\le e^r,\qquad
\|Q(t)-Q(0)\|\le e^r-1.
\tag{5}
\]

The factor from the \(81\) inputs is exactly \(\sqrt{81}/9=1\).
Distinct cell supports give the same bounds globally.
The holomorphic extension uses **transpose**, not conjugate transpose:
\(Q(t)Q(t)^T=\mathbf1\), and charge compatibility also remains exact.
Thus (3) continues holomorphically with covariance
\((\mathbf1/2-Q(t)^TQ(t)/6)C^{-1}\).

At real links its covariance norm is at most \(1/2\), by the
inherited C10 calculation. Equation (5) bounds the change:

\[
\begin{aligned}
\|Q(t)^TQ(t)-Q(0)^TQ(0)\|
&\le e^{2r}-1,\\
\left\|\left(\frac12\mathbf1-\frac16Q(t)^TQ(t)\right)C^{-1}\right\|
&\le\frac12+\frac{e^{2r}-1}{6}
=\frac{2+e^{2r}}6.
\end{aligned}
\tag{6}
\]

For \(r=1/16\), the elementary exponential series gives
\(e^{1/16}<16/15\). Consequently

\[
\begin{gathered}
\frac2{\sqrt3}<\frac76,\qquad
\frac{2+(16/15)^2}{6}=\frac{353}{675}<\frac9{16},\\
\frac2{\sqrt3}e^{1/16}
+\sqrt{\frac{2+e^{1/8}}6}
<
\frac76\frac{16}{15}+\frac34
=\frac{359}{180}<2.
\end{gathered}
\tag{7}
\]

The complete Gaussian norm theorem therefore gives
\(\|\mathbb E_{Q(t)}F\|_{2,\rho}\le\|F\|_{2,\rho}\)
throughout this complex disc. This is an all-degree bound including
every contracted and uncontracted source row. Banach-valued Cauchy
differentiation on radius \(1/16\) proves (4).

For \(k\) specified ordered original-link directions, put each complex
parameter on radius \(1/(16k)\). Every path transport is bounded by
\(e^{\sum|t_j|}\), so the same proof gives the useful extension

\[
\left\|\partial_{t_k}\cdots\partial_{t_1}
       \mathbb E_{Q(t_1,\ldots,t_k)}F\big|_{0}\right\|_{2,\rho}
\le(16k)^k\|F\|_{2,\rho}.
\tag{8}
\]

The order of link multiplication fixes the order of these Lie
derivatives. For \(k\) repeats of the same one-parameter direction,
the single-disc bound is \(k!16^k\). Equation (8) is a bound for
specified derivatives, not for a sum over arbitrarily many links.

There is a stronger bound for a prescribed **simultaneous scalar**
direction. Vary every link as \(U_e(t)=e^{tA_e}U_e\), with fixed
\(A_e\in\mathfrak{su}(2)\) and
\(\max_e\|\operatorname{ad}A_e\|\le1\). Every averaging path has
length at most \(8\). Replacing \(r\) by \(8r\) in (5)--(7) gives

\[
\boxed{
\left\|\left.\frac{d}{dt}\mathbb E_{Q(U(t))}F\right|_{0}
\right\|_{2,\rho}\le128\|F\|_{2,\rho},\qquad
\left\|\left.\frac{d^k}{dt^k}\mathbb E_{Q(U(t))}F\right|_{0}
\right\|_{2,\rho}\le k!128^k\|F\|_{2,\rho}.
}
\tag{8a}
\]

More generally, replace \(8\) by the maximum, over the actual
averaging paths, of the sum of their \(\|\operatorname{ad}A_e\|\).
A zero path budget gives zero derivative. This refinement,
proposed by the coordinating root, has no volume factor.
Its coefficients are fixed commuting scalars. The
Grassmann-valued Ward field \(v_{e,a}\) in the next section does
not meet that hypothesis; its full multiplication cost must still
be paid as below.

### Direct complete coefficient-value version

The same constants \(16\) and \(128\) hold in the **order-zero
complete coefficient norm** of
[W5, equations (2) and (4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md),
at either \(h=1\) or \(h=2\). This is a separate monomial proof,
not a comparison with the C10 decomposition norm. All retained
Majorana generators, odd tags, commuting tags, and their prescribed
source weights remain. As in W5, an infinite or commuting source
family requires a finite complete weighted coefficient sum.

For one fine canonical coordinate, the conditional mean
\(Q(t)^T\chi/\sqrt3\) has at most three coarse color coefficients
at its unchanged spinor position and its own coarse site. Each
coefficient has modulus at most \(e^r/(9\sqrt3)\), uniformly in
the real background. Its **sum of individual coefficient suprema**
therefore costs at most \(h e^r/(3\sqrt3)\).

For a selected even set of fine canonical coordinates, the Gaussian
contraction is its complete covariance Pfaffian. Equation (6)
bounds it by
\(\big[(2+e^{2r})/6\big]^{\text{selected size}/2}\).
For a monomial of degree \(|I|\), sum over which coordinates are
contracted and which remain in their full conditional means.
The selected-subset Wick expansion, followed by the triangle
inequality for every output coefficient, gives

\[
\begin{aligned}
&\sum_{I,A,\alpha}h^{|I|}\rho^{A+\alpha}
 \sup_U|(\mathbb E_{Q(t)}F)_{I,A,\alpha}(U)|\\
&\quad\le
\sum_{I,A,\alpha}
\left[
\frac{h e^r}{3\sqrt3}
+\sqrt{\frac{2+e^{2r}}6}
\right]^{|I|}
\rho^{A+\alpha}\sup_U|F_{I,A,\alpha}(U)|.
\end{aligned}
\tag{8b}
\]

Here \(I,A,\alpha\) are precisely W5's fermion, odd-source, and
commuting-source coefficient labels. The full Pfaffian bound is
applied before the subset sum; there is no Wick factorial.
The coefficient sum remains outside the gauge supremum. The same
base gauge domain is used on both sides.

At \(r=1/16\) the bracket in (8b) is strictly less than

\[
\begin{array}{c|c}
h=2 & \displaystyle\frac{56}{135}+\frac34
              =\frac{629}{540}<2\\[2mm]
h=1 & \displaystyle\frac{28}{135}+\frac34
              =\frac{517}{540}<1 .
\end{array}
\tag{8c}
\]

Cauchy's formula now proves (4), (8), and (8a) in this complete
coefficient **value** norm as well. The covariance, all source
weights, and the full conditional normalization are unchanged.
This does not grant W5's gauge-derivative jets, connected support,
growing direction weights, or physical conditional mixing for free.
The full odd-variation budget (14) below is asserted only in C10:
its Hilbert-row multiplication bounds are not transferred to the
stronger coefficientwise gauge-supremum norm.

## 3. Actual supersymmetry variation of this kernel

Keep the complete thermal variation \(Q_\xi\) of
[the original Ward theorem, equations (15)--(22)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/ward/current_and_ward.md).
The commuting test spinor \(\xi\) has all four spinor positions and
the original antiperiodic temporal continuation. In particular

\[
(gQ_\xi\lambda_x^a)_\alpha
=-[\gamma(F_x^a)\xi_x]_\alpha,\qquad
Q_\xi U_e=v_{e,a}T_aU_e,
\]
\[
g v_{x\mu,a}
=\frac{g^2}{2}\left[
\lambda_x^{aT}C\gamma_\mu\xi_x+
(\operatorname{Ad}U_{x\mu})^{ab}
\lambda_{x+\mu}^{bT}C\gamma_\mu\xi_{x+\mu}\right].
\tag{9}
\]

The free spinor index \(\alpha\) is retained; \(a,b\) have their
inherited adjoint-color meanings. Hold the retained \(\chi\) fixed
when applying the original fine-field derivation to the kernel.
The source's \(\gamma(F)\) denotes its complete clover Clifford
row; the separate C10 argument \(F(\lambda,\eta)\) is still the
entire relative-density polynomial.
The graded product rule gives the explicit polynomial insertion

\[
\boxed{
gQ_\xi K
=-\sqrt3\,
\big[Q\gamma(F)\xi-g(Q_\xi Q)\lambda\big]^TC
\left(\chi-\frac{Q\lambda}{\sqrt3}\right)K.
}
\tag{10}
\]

The first bracket is the displayed even vector; its entries are
formed in that order before its transpose is taken. The
\((Q_\xi Q)\lambda\) term is quadratic in the complete fine
Majorana field. Thus (10) retains its cubic kernel contact.
Each occurrence of a link in a forest transport is differentiated;
no gauge dependence of \(Q\) is held artificially fixed.

The two contributions admit an explicit complete-norm budget.
For the part from varying \(Q\), multiply the input \(F\) by the
entire odd row \(g v_{e,a}\), then use (4). Since \(h=2\),

\[
\|g v_{x\mu,a}\|_{2,\rho}
=g^2\sqrt{\|\xi_x\|_2^2+\|\xi_{x+\mu}\|_2^2}.
\tag{11}
\]

The endpoint rows have distinct supports; all spin and color
coordinates contribute to their Hilbert row norms. The coefficient
in (11) includes the radius-two multiplication cost. Therefore the
gauge-dependent part of the fermionic kernel has norm at most

\[
16g^2
\sum_{\substack{e=(x,x+\mu)\ {\rm in\ the\ averaging\ forest}\\a=1,2,3}}
\sqrt{\|\xi_x\|_2^2+\|\xi_{x+\mu}\|_2^2}\,\|F\|_{2,\rho}.
\tag{12}
\]

For the fine-fermion shift in (10), the uncontracted \(\chi\) row
costs \(2\) and the contracted fine row costs \(2/\sqrt3\).
The resulting bound is

\[
(2\sqrt3+2)\,\|Q\gamma(F)\xi\|_2\,\|F\|_{2,\rho}
\le66\,\|\xi\|_{\ell^2}\|F\|_{2,\rho}.
\tag{13}
\]

For the last inequality use the actual clover: each of its six
plane coefficient vectors has norm at most \(2\) on every compact
field. The complete Clifford row therefore obeys
\(\|\gamma(F)\xi\|_{\ell^2}\le12\|\xi\|_{\ell^2}\);
\(\|Q\|\le1\) and \(24\sqrt3+24<66\).

One \(3^4\) forest has exactly \(80\) edges and vertex degree at
most \(5\). Cauchy--Schwarz in (12) consequently gives the cellwise
test-budget form

\[
\boxed{
\left\|
\frac{\int d\gamma_0(\lambda)\,(gQ_\xi K)F}
     {2^{-6V_c}e^{-\chi^TC\chi}}
\right\|_{2,\rho}
\le(66+960g^2)
\sum_{\rm cells}
\left(\sum_{x\ {\rm in\ that\ cell}}\|\xi_x\|_2^2\right)^{1/2}
\|F\|_{2,\rho}.
}
\tag{14}
\]

Indeed \(16\cdot3\sqrt{80\cdot5}=960\).
The displayed test-spinor sum is not suppressed. A growing
extensive test is not assigned a volume-independent norm.
Equation (14) controls the fermionic kernel contact; its order-one
term is not a small supersymmetry-breaking estimate.
It is not a connected-support theorem. The coefficient
\(Q\gamma(F)\xi\) contains the original clover paths, which can
touch links outside the averaging cell. Its full functional
support, all averaging paths, and the support of the input \(F\)
remain. A supported-activity representation must retain their
actual union.

## 4. Full density Ward transport and the reference contact

The exact transport of the original Ward functional is already
proved in the cited source; it is not counted as a new result.
The new bound (4) supplies one explicit differentiated-kernel norm
that was previously left unspecified.

At fixed gauge field, consider first the **fermionic** contact
reference. The density relative to \(d_C\lambda\) is
\(2^{-6V_f}e^{-\lambda^TC\lambda}F\), and its full rescaled odd
variation is

\[
gQ_\xi\!\left(2^{-6V_f}e^{-\lambda^TC\lambda}F\right)
=2^{-6V_f}e^{-\lambda^TC\lambda}
\left[gQ_\xi F+
2(\gamma(F)\xi)^TC\lambda\,F\right].
\tag{15}
\]

The second term is the reference-density contact. The operator
inside brackets includes multiplication as well as a derivation;
it must not be treated as a Leibniz derivation on relative
densities. For the actual complete input, reference and opposite
interaction terms cancel in (15) before estimating the physical
Ward defect.

For the full later joint reference
\(\pi_j(U)dU\,d\gamma_0(\lambda)\) of the reference-transport
theorem, the physical density relative to Haar/Berezin measure
also contains \(\pi_j\). The complete bracket in (15) is then
replaced by

\[
gQ_\xi F+
\bigl[gQ_\xi\log\pi_j(U)
      +2(\gamma(F)\xi)^TC\lambda\bigr]F.
\tag{16}
\]

The positive \(\pi_j\) and its derivative are retained. Only the
initial product-Haar reference has \(\pi_0=1\), when this added
contact is zero. If \(\pi_j\) is instead absorbed into \(F\), its
variation is already part of \(gQ_\xi F\); it is not deleted.
This reference-gauge contact is distinct from the derivative of
the normalized forward gauge kernel.

With a complete normalized auxiliary gauge kernel, compact
integration by parts gives the full fine-field transport identity:
the block of (15), or of the full bracket (16) when \(\pi_j\) is
present, plus the fermionic-kernel contact
(10) plus the gauge-kernel variation is zero, coefficient by
coefficient, with all original sources held in their prescribed
order. The derivative of the positive gauge-kernel normalizer
belongs to that last variation. Its bound is **not** supplied by
(4). Complete auxiliary integration cancels these kernel contacts
by the pointwise normalization of the kernels, retaining the
original signed physical \(Z_m\).

The physical marked input must use the complete
\(\partial_\mu^cS_\mu+B_0+m\sum_a\gamma(F^a)\lambda^a\)
and the original source
variations, not separately bounded action pieces. In particular
the full cubic Wilson term in \(B_0\) has coefficient \(1/\beta\),
and its original coupling derivative has coefficient
\(-1/\beta^2\), exactly as in
[PR158, equations (7)--(9)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md).
All source contacts, source derivatives, higher-fermion sectors,
and thermal seam terms remain in that input. At scalar Pfaffian
zeros the identities are complete polynomial identities.

## 5. What is newly supplied and what remains

Equations (4), (8), and (8a) are quantitative bounds for the actual
coefficient-three Majorana kernel in both stated complete value
norms; (14) is the C10 odd-contact bound. They require neither a physical inverse nor a positive
physical background Pfaffian. They can be used as local kernel
marks in a complete, independently justified connected-activity
estimate.
At a later step the differentiated links are links of that step.
Pulling their variations back to the original microscopic links
requires the actual chain rule and path multiplicities; no
depth-independent microscopic derivative bound is inferred.

They do not prove a small norm for the **total** transported
supersymmetry defect after physical cancellations. The actual
gauge-kernel and reference-measure variation, the complete source
dictionary, the supported activity representation, and physical
signed normalization still need their own suppliers. In
particular the backward reference gauge law of the averaged
compact block need not factor by cells. Its full-density
contraction does not justify importing a local cluster theorem
without checking that theorem's hypotheses for that law.

No Ward determinant, critical trajectory, continuum
supersymmetry restoration, or repeated interacting closure is
inferred. This is a bounded kernel-contact contribution to the
joint renormalization-group and Ward problem.
