# A continuum Wilsonian route to four-dimensional supersymmetric Yang–Mills

## 1. Status, target, and provenance

**Target:** one interacting, untwisted, four-dimensional \(\mathcal N=1\), \(SU(2)\) quantum theory, with its complete physical correlation functions, positive spacetime reconstruction, supersymmetry currents, all four real supercharges, and a supersymmetric vacuum in a specified sector.

**Current result:** the exact covariance and supporting fixed-point results of Sections 4–11, extended in Sections 16–18 by explicit gauge-chart and ghost-contour tests, a covariant scalar shell Gaussian, complete-source Gram/Pfaffian radius estimates, weighted integration of unbounded densities, an explicit norm and derivative bound for the complete physical-gluino interaction factor, and a common density-level symmetry criterion. The actual nonperturbative supersymmetric gauge measure and its continuum limit are not constructed here.

- Date: 26 November 2026, Asia/Shanghai.
- Human operator: Li Botao (`lbotao399-stack`).
- Authoring system: ChatGPT, GPT-6 Astra Pro; root, `susy_functional_rg`, and `constructive_frg_audit` agents.
- Separate scope and finite-algebra reviewer: `frg_milestone_review`, ChatGPT, GPT-6 Astra Pro. These are internal AI reviews, not external human refereeing or formal verification.
- Initial input commit: `d7bd2c16ec772371aa3fbef24efab61c61e97b0a`.
- Continuation input: `a4d470c9c68d30df6db51bd42ad8749dffe54de9` (merged PR 171); continuation branch `work/170-weighted-flow-domain`, same Issue 170 and single-file scope.
- Task: [Issue 170](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/170).
- Independent route and file scope: `n1/research/functional_20261126/exact_wilsonian_flow.md`.
- Existing comparison gates: B08, C14, C15, and the continuum/current/supercharge gates in the [pinned lattice catalog](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d7bd2c16ec772371aa3fbef24efab61c61e97b0a/n1/milestones/catalog.md).

**Reviewed continuum ledger: 3/100; the initial review is recorded in Section 14 and the continuation review in Section 19.** The three points concern a generic supporting integration theorem. They are not a claim that three percent of the physical existence theorem is proved. The lattice scores are separate.

All interactions and generated source coefficients are retained. The flow is a smooth covariance decomposition. No momentum-sector deletion, finite operator ansatz, or replacement of the complete theory by a symmetry subsector is used. Auxiliary examples below are explicitly separate mathematical models.

## 2. Which fixed point is needed?

There are two different questions.

1. **Scaling fixed point:** the expected ultraviolet endpoint of pure supersymmetric Yang–Mills is the free Gaussian theory. A nonzero interacting coupling at a fixed physical scale is compatible with approaching that endpoint as the ultraviolet scale increases.
2. **Fixed point of an integral equation:** a contraction theorem may construct an entire interacting trajectory satisfying its boundary and renormalization conditions. This fixed point is a path of actions or densities, not a scale-invariant interacting theory.

For orientation, in the conventional canonically normalized coupling, the one-loop coefficient for one adjoint Weyl gluino and an \(SU(2)\) gauge field is

\[
\frac{11}{3}\,2-\frac{2}{3}\,2=6.
\]

The **one-loop equation only**, with \(\Lambda\) the energy scale, is

\[
\Lambda\frac{\partial g}{\partial\Lambda}
=-\frac{6g^3}{16\pi^2}.
\]

Its exact solution within that one-loop equation is

\[
\frac{1}{g(\Lambda)^2}
=\frac{1}{g(\Lambda_0)^2}
+\frac{3}{4\pi^2}\log\frac{\Lambda}{\Lambda_0}.
\]

This calculation fixes the intended ultraviolet direction. It is not used to assert a solution of the full quantum flow or to award any continuum-construction points. The standard supersymmetric gauge beta function is recorded in [Martin, Section 6.5](https://arxiv.org/html/hep-ph/9709356v7#S6.SS5); supersymmetric functional-flow calculations are [Falkenberg–Geyer](https://arxiv.org/abs/hep-th/9802113) and [Bonini–Vian](https://arxiv.org/abs/hep-th/9802196).

## 3. Full superspace field content and the missing measure

Use an unrestricted off-shell adjoint vector superfield \(V\), without imposing Wess–Zumino gauge. Retain the gauge ghost superfields \(c_+,\bar c_+\), antighost superfields \(c_-,\bar c_-\), their nonminimal multiplier superfields \(B,\bar B\), and every corresponding antifield. The unbarred superfields \(c_+,c_-,B\) are chiral; \(\bar c_+,\bar c_-,\bar B\) are antichiral. Here chirality means annihilation by \(\bar D_{\dot a}\), and antichirality means annihilation by \(D_a\), with \(D_a,\bar D_{\dot a}\) the superspace covariant derivatives. Physical Weyl-spinor indices are kept intact.

The classical gauge-invariant source action and superspace integration normalization are those of [Bonini–Vian, Section 3](https://arxiv.org/pdf/hep-th/9802196). Their displayed normalization is

\[
S_{\mathrm{SYM}}
=-\frac{1}{128g^2}\operatorname{Tr}
\int d^4x\,d^2\theta\,W^aW_a,
\qquad
W_a=\bar D^2\bigl(e^{-gV}D_a e^{gV}\bigr).
\]

Here \(a\) is a Weyl-spinor index, \(\bar D^2\) is the contracted pair of antichiral superspace derivatives in that source's convention, and the trace is its invariant matrix trace. This is the reference **Lorentzian classical expression in that paper's conventions**, not a claimed positive Euclidean measure. Its Euclidean reality contour, gauge-fixing functional, and normalization must be specified together in Task 02. In particular, its prefactors must not be combined silently with the component normalization of `n1/joint_bv.md`.

For the following exact gauge algebra, absorb the gauge-parameter phases into the ghosts. The odd gauge derivation \(s\) acts by

\[
\begin{aligned}
s(e^{gV})&=e^{gV}c_+-\bar c_+e^{gV},\\
sc_+&=-c_+^2,&s\bar c_+&=-\bar c_+^2,\\
sc_-&=B,&sB&=0,\\
s\bar c_-&=\bar B,&s\bar B&=0.
\end{aligned}
\]

The graded Leibniz rule gives, without expanding the vector superfield,

\[
\begin{aligned}
s^2(e^{gV})
&=(e^{gV}c_+-\bar c_+e^{gV})c_+
  +e^{gV}(-c_+^2)
  +\bar c_+^2e^{gV}
  +\bar c_+(e^{gV}c_+-\bar c_+e^{gV})\\
&=0.
\end{aligned}
\]

Nilpotence on the two ghosts follows from \(s(c_+^2)=(sc_+)c_+-c_+(sc_+)=0\), and the same calculation for \(\bar c_+\). It holds directly on the nonminimal pairs. This is the gauge part; it is not an asserted nonperturbative quantum master solution.

The rigid supersymmetry generators \(Q_a,\bar Q_{\dot a}\) act as supertranslations on every full superfield and its sources. They can be retained as separate Ward identities. A later common extended master action may encode them with the repository's commuting supersymmetry ghosts and odd translation ghost. That extension must preserve the source convention for the translation-ghost variation and must be verified for this same regulator.

**Boundary prescription:** periodic superfields on a finite Euclidean four-torus are the initial symmetry-preserving setting. Periodic fermions lead to a supertrace interpretation, not automatically a nonzero positive thermal trace. The final zero-temperature physical vacuum prescription remains a separate task. The intended prescription retains every zero mode, including its source dependence and any sectors saturated by fermionic insertions; defining that prescription for the complete covariance is part of Task 02.

The following are not yet supplied: a global gauge-fixing integration domain; contours for every commuting auxiliary/ghost coordinate; treatment of all configurations admitted by the chosen gauge prescription; a nonzero physical normalization; and an interacting ultraviolet density satisfying the regulated quantum gauge identity. Extra ghosts required by any eventual change to a background gauge must be included explicitly. The unconstrained-superfield formalism and a positive component integral cannot be identified without a proved comparison.

## 4. Exact smooth covariance prescription

Work in Euclidean momentum space for the covariance. Let \(\Lambda_0\) be the initial ultraviolet scale and \(0<\Lambda\leq\Lambda_0\) the running scale. Write \(\Delta^{AB}\) for the complete free gauge-fixed propagator in the convention of [Igarashi–Itoh–Morris, Section 2](https://arxiv.org/pdf/1904.08231). The labels \(A,B\) collect field species and spacetime or superspace arguments; repeated labels include integration and preserve the original spinor contractions. The parity of \(\phi^A\) is \(\epsilon_A\). No physical spinor components are expanded.

Use the same scalar cutoff profile throughout each complete off-shell supermultiplet:

\[
K_\Lambda(p)=\exp\!\left[-\left(\frac{p^2}{\Lambda^2}\right)^2\right].
\]

It is strictly positive at every finite momentum, equals one at zero momentum, decreases rapidly at high momentum, and has vanishing first derivative as a function of \(p^2/\Lambda^2\) at zero. The integrated covariance is

\[
\bar\Delta_{\Lambda,\Lambda_0}^{AB}(p)
=\left[K_{\Lambda_0}(p)-K_\Lambda(p)\right]\Delta^{AB}(p).
\]

For \(0<\Lambda_2\leq\Lambda_1\leq\Lambda_0\), direct subtraction proves

\[
\bar\Delta_{\Lambda_2,\Lambda_0}^{AB}
=\bar\Delta_{\Lambda_1,\Lambda_0}^{AB}
+\bar\Delta_{\Lambda_2,\Lambda_1}^{AB}.
\]

Define \(t=\log(\Lambda_0/\Lambda)\), so \(\partial_t=-\Lambda\partial_\Lambda\). Exact differentiation gives

\[
\partial_t\bar\Delta_{\Lambda,\Lambda_0}^{AB}(p)
=4\left(\frac{p^2}{\Lambda^2}\right)^2
  \exp\!\left[-\left(\frac{p^2}{\Lambda^2}\right)^2\right]
  \Delta^{AB}(p).
\]

Scalar functions of spacetime derivatives commute with rigid supertranslations. Thus the cutoff itself respects rigid supersymmetry on full superfields. This algebraic fact does not establish invariance of the still-unconstructed integration domain, measure, or source normalization.

For a scalar free factor \(1/p^2\), the integrated factor has the exact extension

\[
\left.\frac{K_{\Lambda_0}(p)-K_\Lambda(p)}{p^2}\right|_{p=0}=0.
\]

The value follows by differentiating the numerator with respect to \(p^2\) at zero. For these scalar propagator factors, the zero mode receives no covariance from this shell. This calculation does not define the zero-mode covariance of the complete supermatrix. For example, the same profile gives the different exact extension

\[
\left.\frac{K_{\Lambda_0}(p)-K_\Lambda(p)}{(p^2)^2}\right|_{p=0}
=\frac1{\Lambda^4}-\frac1{\Lambda_0^4}.
\]

The retained-zero-mode prescription, its compatibility with supersymmetry, and the final interacting integration remain part of Task 02. No inverse of the zero-momentum kinetic operator is asserted by either extension.

## 5. Exact density flow, action flow, and gauge identity

Use units \(\hbar=1\), so the Boltzmann weight is \(e^{-S}\). This fixes units and does not impose a loop expansion. Write \(S=S_0+S_I\) in the source's convention: \(S_I\) is the complete interaction, with all antifields and physical sources retained. The free action is

\[
S_0
=\frac12\phi^A K_\Lambda^{-1}\Delta^{-1}_{AB}\phi^B
+\phi_A^*K_\Lambda^{-1}R^A{}_B\phi^B,
\]

where \(\phi_A^*\) is the opposite-parity antifield and \(R^A{}_B\phi^B\) is the free off-shell gauge differential. Here \(R\) follows Igarashi–Itoh–Morris's right-acting convention. The gauge derivation in Section 3 is left acting. Their matrices obey the conversion in that paper's Appendix A.2,

\[
R^A{}_{B,\mathrm{left}}
=(-1)^{\epsilon_A}R^A{}_{B,\mathrm{right}}.
\]

They must not be identified without this conversion. The free-action formula requires an admissible nonzero-mode inverse and the separate zero-mode prescription stated above. Use the antifield-dependent shifted field coordinates of Igarashi–Itoh–Morris, Appendix A.1:

\[
\phi_\Lambda^A
=\phi^A_{\mathrm{unshifted},\Lambda}
+[(1-K_\Lambda)\Delta]^{AB}R^C{}_B\phi_C^*.
\]

This shift uses the source's single-scale covariance \((1-K_\Lambda)\Delta\). The density integration below uses the interval covariance \((K_{\Lambda_0}-K_\Lambda)\Delta\). The initial interaction at \(\Lambda_0\) must already be expressed in its corresponding shifted coordinates; that initial shift is generally nonzero. The flow derivative is taken at fixed shifted coordinates. Keeping the antifields fixed without this convention while importing that paper's flow would be an unjustified change of variables.

On a domain where Gaussian–Berezin integration is defined, the exact density evolution is

\[
e^{-S_{I,\Lambda}}
=\exp\!\left[
\frac12(-1)^{\epsilon_A}\bar\Delta_{\Lambda,\Lambda_0}^{AB}
\frac{\partial^l}{\partial\phi^B}
\frac{\partial^r}{\partial\phi^A}
\right]e^{-S_{I,\Lambda_0}}.
\]

Here left and right derivatives have their usual graded product rules; their displayed order is part of the definition. For unbounded bosonic data this exponential denotes the Gaussian integration operator when its integral exists, not an assumed convergent series of derivatives. Section 6 gives a genuine convergent realization on a specified complete algebra.

Covariance addition and Gaussian convolution give exact composition. Differentiating the density and using its exponential form gives the full Polchinski equation:

\[
\boxed{
\partial_t S_I
=-\frac12
\frac{\partial^r S_I}{\partial\phi^A}
\partial_t\bar\Delta^{AB}
\frac{\partial^l S_I}{\partial\phi^B}
+\frac12(-1)^{\epsilon_A}
\partial_t\bar\Delta^{AB}
\frac{\partial^l}{\partial\phi^B}
\frac{\partial^r S_I}{\partial\phi^A}.
}
\]

This is the exact equation for the entire interaction. Its use as a differential equation requires the corresponding derivative domain; otherwise the integrated density equation is primary.

For two test functionals \(F,G\), the regulated antibracket and Batalin–Vilkovisky measure operator are

\[
(F,G)_{K_\Lambda}
=\frac{\partial^rF}{\partial\phi^A}K_\Lambda
  \frac{\partial^lG}{\partial\phi_A^*}
-\frac{\partial^rF}{\partial\phi_A^*}K_\Lambda
  \frac{\partial^lG}{\partial\phi^A},
\]

\[
\Delta_{K_\Lambda}F
=(-1)^{\epsilon_A+1}
  \frac{\partial^r}{\partial\phi^A}K_\Lambda
  \frac{\partial^r}{\partial\phi_A^*}F.
\]

The master equation to impose on the same complete action is

\[
\boxed{\frac12(S,S)_{K_\Lambda}-\Delta_{K_\Lambda}S=0.}
\]

The cutoff in the antibracket, the free antifield term, and the shifted-coordinate convention belong together. A classical supersymmetric bare action alone is not an asserted solution of this regulated quantum equation.

Igarashi–Itoh–Morris prove the algebraic compatibility of the flow and this identity and demonstrate it perturbatively. Their Section 2.2 also states a crucial restriction: satisfying the master equation at the Gaussian scaling fixed point, even together with its first-order deformation, does not prove it along the complete interacting trajectory. Boundary data for that trajectory must enforce the full identity. This restriction is retained in Tasks 05, 09, and 10.

## 6. A proved nonperturbative integration theorem

This theorem is a mathematical supporting result. Its variables are auxiliary Gaussian and exterior-algebra variables, not a component truncation of the physical superfields.

### 6.1 Complete algebra and exact contraction signs

Let \(E\) be a real separable Banach space carrying a centered Gaussian probability measure. For \(t\geq0\), let \(B_t\) be convolution with the law of \(\sqrt t\) times that Gaussian variable. On bounded uniformly continuous functions,

\[
B_{t+s}=B_tB_s,\qquad B_t1=1,\qquad \|B_t\|\leq1.
\]

Strong continuity follows from uniform continuity and dominated convergence as \(\sqrt t\) times the Gaussian tends to zero in probability. Positivity here is a hypothesis on this auxiliary bosonic Gaussian; it has not been proved for every commuting coordinate of a superspace gauge integral.

For \(\rho>0\), complete the exterior algebra on countably many generators \(\psi_i\) in its weighted coefficient norm. If \(I\) ranges over finite increasing subsets and \(\psi_I\) denotes their ordered product, the norm is

\[
\left\|\sum_I f_I\psi_I\right\|_\rho
=\sum_I|f_I|\rho^{|I|}.
\]

Use the unital Banach superalgebra of bounded uniformly continuous functions from \(E\) to this completion, with norm

\[
\|F\|=\sup_{x\in E}\|F(x)\|_\rho.
\]

Multiplication satisfies \(\|FG\|\leq\|F\|\|G\|\), because exterior multiplication combines disjoint increasing words with a sign and the weights multiply. A left exterior derivative deletes one generator, so

\[
\left\|\frac{\partial^lF}{\partial\psi_i}\right\|
\leq\rho^{-1}\|F\|.
\]

Let \(J_{ij}=-J_{ji}\) be the odd covariance, and suppose the explicit sum

\[
q=\rho^{-2}\sum_{i<j}|J_{ij}|
\]

is finite. Define its even contraction operator by

\[
\Delta_J
=\sum_{i<j}J_{ij}
  \frac{\partial^l}{\partial\psi_j}
  \frac{\partial^l}{\partial\psi_i}.
\]

The two derivative bounds give \(\|\Delta_J\|\leq q\). The sign convention is fixed by

\[
\frac{\partial^l}{\partial\psi_j}
\frac{\partial^l}{\partial\psi_i}(\psi_i\psi_j)=1,
\qquad i<j,
\]

so \(\Delta_J(\psi_i\psi_j)=J_{ij}\). The reverse derivative order has the opposite sign.

### 6.2 Exact complete density evolution

The integration operator, here denoted \(T_t\), is

\[
T_t=B_t e^{t\Delta_J}.
\]

The operator exponential converges in norm because \(\Delta_J\) is bounded. Bosonic convolution commutes with exterior differentiation. Hence

\[
\boxed{
T_{t+s}=T_tT_s,\qquad T_t1=1,\qquad \|T_t\|\leq e^{tq}.
}
\]

For an increasing word with indices \(i_1<\cdots<i_n\), the complete formula is

\[
e^{\Delta_J}\psi_{i_1}\cdots\psi_{i_n}
=\sum_{r=0}^{\lfloor n/2\rfloor}
\sum_{1\leq j_1<\cdots<j_{2r}\leq n}
(-1)^{\sum_{b=1}^{2r}(j_b-b)}
\operatorname{Pf}\!\left((J_{i_{j_a}i_{j_b}})_{a,b=1}^{2r}\right)
\prod_{\ell\notin\{j_1,\ldots,j_{2r}\}}^{\text{in increasing order}}\psi_{i_\ell}.
\]

The Pfaffian is the signed sum over pairings of the selected indices, with the empty Pfaffian equal to one. To prove the formula, expand the operator exponential. In its term of order \(r\), only choices of disjoint derivative pairs survive. The \(r!\) orders of those even pairs cancel its factorial denominator. The signs of pairings give the Pfaffian; moving the selected positions to the front gives \((-1)^{\sum_b(j_b-b)}\). This accounts for every contraction and every retained coefficient. It is a finite proof for each word and an identity on the complete algebra by bounded extension.

Finite exterior polynomials are dense in the exterior completion. Extend the Wick operator there first, and then apply that bounded operator pointwise to the bosonic argument. Its uniform operator bound makes this a bounded operator on the stated function algebra. Finite-generator polynomial-valued functions need not be dense in that whole function space in its supremum norm; no such density is used. No interaction degree is discarded. Odd external sources can be included among the generators with zero covariance rows and columns; their complete generated coefficients remain in the algebra.

The same argument works for two distinct admissible shell covariances: bosonic covariances add under convolution, and even constant exterior-contraction operators commute. It gives exactly the two-scale covariance composition in Section 4.

Let \(W_0\) be an arbitrary even element of this algebra. Then

\[
W_t=T_tW_0
\]

is a well-defined complete density at every finite \(t\). It is defined at fixed coupling through the actual input \(W_0\); no coupling or loop series is assumed.

### 6.3 A genuine fixed-point construction of the regulated flow

For fixed \(T>0\), consider continuous paths \(W_t\) in the algebra, with the supremum norm over \(0\leq t\leq T\). The mild equation is

\[
W_t=B_tW_0+\int_0^t B_{t-s}\Delta_JW_s\,ds.
\]

For two paths \(W,\widetilde W\), the difference of their right-hand sides is bounded by

\[
\sup_{0\leq t\leq T}
\left\|\int_0^t B_{t-s}\Delta_J(W_s-\widetilde W_s)\,ds\right\|
\leq Tq\sup_{0\leq s\leq T}\|W_s-\widetilde W_s\|.
\]

Therefore \(Tq<1\) gives a unique fixed point by the contraction theorem. Starting the iteration at \(W_t^{(0)}=B_tW_0\), the error after \(n\) iterations obeys

\[
\sup_{0\leq t\leq T}\|W_t-W_t^{(n)}\|
\leq\frac{(Tq)^{n+1}}{1-Tq}\|W_0\|.
\]

The explicit solution \(B_t e^{t\Delta_J}W_0\) satisfies the mild equation, by integrating the bounded exponential. Consecutive intervals give the unique density evolution for all finite times. This is a fixed point for a **regulated path with prescribed input**, not the still-missing ultraviolet boundary-value problem for the interacting gauge theory.

### 6.4 Logarithmic action and explicit stability

Suppose \(\epsilon=\|W_0-1\|\) satisfies \(e^{Tq}\epsilon<1\). Since \(T_t1=1\),

\[
\|W_t-1\|\leq e^{tq}\epsilon<1.
\]

The inverse and logarithm converge in the Banach algebra. Define the exact interaction \(I_t=-\log W_t\), using the branch through one. Summing their norm bounds gives

\[
\boxed{
\|W_t^{-1}\|\leq\frac1{1-e^{tq}\epsilon},\qquad
\|I_t\|\leq-\log(1-e^{tq}\epsilon).
}
\]

For even \(I_0\), a sufficient condition is

\[
W_0=e^{-I_0},\qquad
\|I_0\|<\log(1+e^{-Tq}),
\]

because \(\|e^{-I_0}-1\|\leq e^{\|I_0\|}-1\). This is analyticity of a map on a bounded algebra, not analyticity of the physical unbounded gauge interaction in a coupling disk.

For two initial actions with norms at most \(r\), let \(\delta=e^{Tq}(e^r-1)<1\). The exponential difference estimate and the telescoping logarithm series imply

\[
\|I_t-\widetilde I_t\|
\leq\frac{e^{tq+r}}{1-\delta}\|I_0-\widetilde I_0\|.
\]

Denote the bosonic Gaussian generator by \(L_B\), and its domain by \(D(L_B)\). If the initial density satisfies \(W_0=e^{-I_0}\in D(L_B)\), the exact strong differential form is

\[
\partial_t I_t=-e^{I_t}(L_B+\Delta_J)e^{-I_t}.
\]

The full functional dependence is retained. Where successive logarithmic charts exist, composition follows by exponentiating and using \(T_{t+s}=T_tT_s\), with the branch continued from the prescribed input.

## 7. Joint action and supersymmetry-defect estimate

Let \(Q_a\) be a closed odd derivation in the Banach algebra of Section 6, with a unital algebra domain invariant under \(T_t\). Assume the initial action belongs to that domain. All estimates below use the original Banach-algebra norm. Closedness justifies the exponential and logarithm chain rules through convergence of their differentiated series. In particular, differentiation of the \(n\)-th power in the logarithm series has norm at most \(n\|W_t-1\|^{n-1}\|Q_aW_t\|\), so that series converges under the stated small-ball condition. The same argument applies separately to \(\bar Q_{\dot a}\).

Since \(I_0\) is even, \(Q_aW_0=-W_0Q_aI_0\). With \([Q_a,T_t]=Q_aT_t-T_tQ_a\), exact differentiation gives

\[
\begin{aligned}
Q_aW_t
&=T_tQ_aW_0+[Q_a,T_t]W_0\\
&=-T_t(W_0Q_aI_0)+[Q_a,T_t]W_0.
\end{aligned}
\]

Consequently,

\[
\boxed{
Q_aI_t=W_t^{-1}
\left[T_t(W_0Q_aI_0)-[Q_a,T_t]W_0\right].
}
\]

If the measure, covariance, and domain give \([Q_a,T_t]=0\), then

\[
\boxed{
\|Q_aI_t\|
\leq\frac{e^{tq}(1+\epsilon)}{1-e^{tq}\epsilon}\|Q_aI_0\|.
}
\]

In particular, a vanishing initial defect stays zero. If the commutator extends to a bounded operator from the original Banach algebra to itself, its additional contribution is at most

\[
\frac{\|[Q_a,T_t]\|\epsilon}{1-e^{tq}\epsilon},
\]

because \(Q_a1=0\) and \(T_t1=1\). A bound only in the graph norm would instead require that norm of \(W_0-1\) in the numerator and its own tracked constants. The same zero-free denominator controls both the action and the normalized Ward defect.

For example, the exact conditions \(tq\leq\log(4/3)\) and \(\epsilon\leq1/4\) imply

\[
\|I_t\|\leq\log(3/2),\qquad
\|Q_aI_t\|\leq\frac52\|Q_aI_0\|
\]

when the commutator vanishes. These constants follow by substitution, without a small-parameter expansion.

This proves a concrete form of joint control. It does not prove that the physical supersymmetry generators act continuously in this auxiliary algebra. They are generally unbounded; establishing their common graph domains is part of the physical estimate. An ordinary derivation identity also does not replace the second-order quantum master equation.

## 8. Simultaneous quantum gauge and supersymmetry transport

The following finite-dimensional integration theorem explains the exact structural relation. Assume a factorized Batalin–Vilkovisky measure on retained and integrated variables; compatible integration measures and orientations; a gauge-fixing Lagrangian integration cycle; an even integration map; absolute convergence of every coefficient and every derivative used; and no boundary terms in integration by parts. Assume each rigid supersymmetry generator splits compatibly between the retained and integrated factors and preserves the cycle and measure. These are hypotheses, not properties already proved for the proposed gauge model.

Write \(\Delta_{\mathrm{total}}=\Delta_{\mathrm{retained}}+\Delta_{\mathrm{integrated}}\) for the corresponding measure operators. The full retained density is

\[
e^{-S_{\mathrm{retained}}}=\int e^{-S}.
\]

The left side first denotes a density. A logarithmic action is used only where its scalar part is nonzero. Integration by parts yields

\[
\begin{aligned}
\Delta_{\mathrm{retained}}\int e^{-S}
&=\int\Delta_{\mathrm{total}}e^{-S}
  -\int\Delta_{\mathrm{integrated}}e^{-S}\\
&=\int\Delta_{\mathrm{total}}e^{-S}.
\end{aligned}
\]

Using \(\Delta e^{-S}=[(S,S)/2-\Delta S]e^{-S}\), this gives the exact unnormalized defect identity

\[
\left[\frac12(S_{\mathrm{retained}},S_{\mathrm{retained}})
-\Delta_{\mathrm{retained}}S_{\mathrm{retained}}\right]
e^{-S_{\mathrm{retained}}}
=\int\left[\frac12(S,S)-\Delta_{\mathrm{total}}S\right]e^{-S}.
\]

Separately, splitting each rigid generator between the two factors and integrating its integrated-variable derivative gives

\[
(Q_{a,\mathrm{retained}}S_{\mathrm{retained}})
e^{-S_{\mathrm{retained}}}
=\int(Q_{a,\mathrm{total}}S)e^{-S},
\]

and the same formula for \(\bar Q_{\dot a}\). Thus both zero defects are preserved by the same complete integration when the hypotheses hold. Fubini's theorem gives composition. This is the usual pushforward mechanism, with its convergence hypotheses made explicit; see [Mnev, Section 3.1.5](https://user.math.uzh.ch/cattaneo/mnev_h.pdf).

A normalized estimate further needs the inverse retained density. It cannot be inferred from positivity of the bosonic factor alone. Section 10 gives an exact counterexample. The finite-dimensional theorem and Section 6 are supporting results; their simultaneous realization for the full gauge model is Tasks 02–05 and 09.

## 9. Three exact obstructions to a direct contraction proof

### 9.1 Small coupling does not establish large-field membership

For a real variable \(x\) and every \(g>0\),

\[
\|gx^4\|_\infty=\infty,\qquad
\|e^{-gx^4}-1\|_\infty=1.
\]

Therefore the strict small-ball condition in Section 6 fails for this stable interaction at every positive coupling. Weak coupling alone does not place an unbounded gauge interaction in that algebra's action or density neighborhood. A weighted large-field estimate is mandatory.

### 9.2 Exact mode-count cost of the coefficient norm

Take \(m\) independent odd covariance pairs, with \(J_{2j-1,2j}=\sigma\) for \(1\leq j\leq m\) and all other entries zero. This is a test family in the complete algebra. Then

\[
e^{\Delta_J}
=\prod_{j=1}^m\left(1+\sigma
\frac{\partial^l}{\partial\psi_{2j}}
\frac{\partial^l}{\partial\psi_{2j-1}}\right).
\]

The operator norm is exactly

\[
\boxed{\|e^{\Delta_J}\|=
\left(1+\frac{|\sigma|}{\rho^2}\right)^m.}
\]

For the upper bound, multiply the bounds for the individual factors. Equality follows by acting on the unit-norm word \(\rho^{-2m}\psi_1\psi_2\cdots\psi_{2m}\). Each chosen set of contracted pairs yields a distinct remaining word, so the absolute coefficient norm is the full binomial product. Thus the failure of uniformity is sharp in this family. Choosing a growing source radius to suppress this factor must also preserve the norms of the physical interactions and insertions; that compatibility cannot be assumed.

### 9.3 Vacuum constants prevent a blanket strict contraction

For a real constant \(c\) and compatible logarithmic branches,

\[
-\log T_t(e^{-I-c})=c-\log T_t(e^{-I}).
\]

Consequently the complete unrescaled action map has Lipschitz constant at least one on any neighborhood containing nonzero constant shifts. A strict contraction on that entire space is impossible. A trajectory argument must impose appropriate initial/boundary conditions and retain the vacuum normalization as data. Silently erasing it would obstruct the later physical vacuum-energy and supersymmetry-algebra normalization.

This does not contradict Section 6.3: that contraction acts on paths with a fixed input, whereas this obstruction concerns the dependence of a shell action map on freely varying inputs.

## 10. An exact obstruction to a global logarithmic action

This is an auxiliary model, not a reduction of supersymmetric Yang–Mills. Let one bosonic variable \(x\) and two exterior generators have initial action

\[
I_0=\frac a2x^2+h x\psi_1\psi_2,\qquad a>0.
\]

Take \(h,\sigma\in\mathbb R\). Integrate a centered bosonic Gaussian of variance \(t>0\) and an odd shell of covariance \(t\sigma\). First,

\[
e^{-I_0}=e^{-ax^2/2}(1-hx\psi_1\psi_2),
\]

and odd integration replaces \(\psi_1\psi_2\) by \(\psi_1\psi_2+t\sigma\). Completing the bosonic square gives

\[
\mathbb E e^{-a(x+\sqrt t X)^2/2}
=\frac{e^{-ax^2/[2(1+at)]}}{\sqrt{1+at}},
\]

\[
\mathbb E[(x+\sqrt t X)e^{-a(x+\sqrt t X)^2/2}]
=\frac{x}{1+at}\frac{e^{-ax^2/[2(1+at)]}}{\sqrt{1+at}},
\]

where \(X\) is a real standard Gaussian. The complete resulting density is therefore

\[
\boxed{
W_t=
\frac{e^{-ax^2/[2(1+at)]}}{\sqrt{1+at}}
\left[1-\frac{hx}{1+at}(\psi_1\psi_2+t\sigma)\right].
}
\]

Its scalar coefficient vanishes at

\[
x=\frac{1+at}{t\sigma h}
\]

whenever \(t\sigma h\ne0\). The coefficient of \(\psi_1\psi_2\) there is nonzero. Hence the full density exists, a saturated coefficient remains, and a global logarithmic action does not exist even for arbitrarily small nonzero \(h\).

On the real domain \(1-ht\sigma x/(1+at)>0\), the exact logarithm is

\[
I_t=
\frac12\log(1+at)+\frac{ax^2}{2(1+at)}
-\log\left(1-\frac{ht\sigma x}{1+at}\right)
+\frac{hx}{1+at-ht\sigma x}\psi_1\psi_2.
\]

This is a counterexample to an automatic global-log inference, not evidence that the actual supersymmetric gauge density has this particular zero. The physical construction may work with complete densities through such strata instead of requiring a global action chart.

## 11. A positive unbounded example, and a divergent coupling series

The large-field obstruction to the bounded theorem does not make nonperturbative integration impossible. For \(g\geq0\), a real standard Gaussian \(X\), and \(t\geq0\), define the full scalar density

\[
W_t(x)=\mathbb E e^{-g(x+\sqrt t X)^4}.
\]

It obeys \(0<W_t(x)\leq1\). Thus \(I_t=-\log W_t\) exists on the whole real line. Jensen's inequality and the exact Gaussian moments give

\[
\boxed{0\leq I_t(x)\leq g(x^4+6tx^2+3t^2).}
\]

For \(t>0\), Gaussian differentiation gives

\[
\partial_t I_t=\frac12\partial_x^2I_t
-\frac12(\partial_xI_t)^2.
\]

This is a complete nonlinear Wilsonian flow for an unbounded interaction. Its positive scalar integrand is a real input to the argument; Section 10 explains why it cannot be transferred automatically after odd integration.

Moreover, set \(Z(g)=\mathbb E e^{-gX^4}\). Every right derivative at zero exists, but its Taylor coefficients are

\[
\frac{Z^{(n)}(0^+)}{n!}
=(-1)^n\frac{(4n)!}{2^{2n}(2n)!\,n!}.
\]

The exact successive absolute ratio is

\[
\frac{(4n+3)(4n+1)}{n+1}
=16n+\frac3{n+1},
\]

which diverges as \(n\) increases. The Taylor series has radius zero, and the defining real integral diverges at every negative real \(g\). Consequently, convergence of a regulated integral does not imply an analytic coupling disk at the Gaussian point. This scalar example does not settle the convergence of any special supersymmetric observable; it rules out using that inference without proof.

## 12. Independent 100-point continuum ledger

Version 1.0 acceptance criteria retained; continuation evidence added without changing weights or credit. Full credit requires the whole acceptance statement and separate review. Partial evidence receives zero points. The weights measure proof obligations; they are not probabilities, completion times, or interchangeable lattice credits. Definitions, literature review, and passing code alone earn no construction points. Task 01 is deliberately labeled a generic supporting theorem.

| Task | Weight | Acceptance criterion | Depends on | Status |
|---|---:|---|---|---|
| 01. Exact covariance flow | 3 | Complete Gaussian–Berezin integration, signs, composition, and density evolution on the stated algebra; quantitative existence proof. | — | Proved here; separate review in Section 14 |
| 02. Actual regulated gauge model | 5 | One common full superspace action, gauge fixing, every ghost/auxiliary field, sources, contours, zero modes, boundary prescription, and normalization convention. | 01 | Open; explicit chart/contour tests and scalar Gaussian in Section 16 |
| 03. Finite-cutoff existence | 5 | Convergence and a valid physical normalization of that model, retaining vanishing-density and saturated sectors correctly. | 02 | Open |
| 04. Rigid supersymmetry | 4 | Exact identity for that same integral, including domain, Jacobian, regulator, all sources, and contacts. | 02, 03 | Open; generic transport proved |
| 05. Quantum gauge identity | 5 | Regulated master equation for that same model, with its global domain and anomaly conditions verified. | 02, 03 | Open; conditional transport proved |
| 06. Full interaction/source norms | 5 | Norms containing the actual unbounded interaction and complete source hierarchy, with proved multiplication, differentiation, and integration bounds. | 01, 02 | Open; weighted/source-radius bounds in Sections 17–18, actual input membership missing |
| 07. Scale and locality bounds | 4 | Bounds for all covariance sectors, scale derivatives, spatial decay, and source operations, tracking cutoff and volume. | 02, 06 | Open; scalar and canonical free-gluino constants in Sections 16–17 only |
| 08. Uniform local flow theorem | 6 | Exact nonlinear trajectory on a nonzero interval with existence/uniqueness estimates uniform in ultraviolet cutoff and volume in the required regime. | 03, 06, 07 | Open; weighted density transport is not physical next-input closure |
| 09. Joint symmetry/flow estimates | 5 | Both full symmetry identities, allowed defects, and contacts propagated in the same physical norm and domain. | 04, 05, 08 | Open; common density graph criterion in Section 18 remains conditional for the physical model |
| 10. Physical critical trajectory | 8 | Interacting coupling and zero-soft-mass trajectory with fixed physical renormalization conditions in that common domain. | 08, 09 | Open |
| 11. Uniform ultraviolet induction | 10 | Arbitrarily many ultraviolet scales, controlled accumulated losses, and correct asymptotically free boundary behavior. | 07–10, 12 | Open |
| 12. Large fields and gauge strata | 7 | Every configuration and gauge/topological stratum admitted by the chosen prescription, including zero modes and sign issues, beyond local vacuum charts. | 03, 06, 07 | Open |
| 13. Composite-source hierarchy | 5 | All declared composite operators and collision contacts in one compatible physical normalization. | 06, 08–10 | Open |
| 14. Continuum correlations | 6 | Removal of the ultraviolet cutoff for a complete compatible hierarchy, preserving normalization and identities. | 11–13 | Open |
| 15. Volume and infrared limits | 7 | Specified physical large-volume/infrared limits and vacuum sector without assuming a mass gap. | 14 | Open |
| 16. Positive reconstruction | 5 | Reflection positivity of physical observables and a positive Hilbert-space reconstruction. | 03, 14, 15 | Open |
| 17. Nontrivial interaction | 2 | A controlled limiting physical observable witnessing interaction. | 14, 15 | Open |
| 18. Currents and stress tensor | 2 | Renormalized physical currents, normalization, and single/multiple insertion identities. | 09, 13–15 | Open |
| 19. Physical supercharges | 3 | All charges and adjoints on common dense domains, with convergence of localized charges. | 15, 16, 18 | Open |
| 20. Algebra and vacuum | 3 | Physical supersymmetry algebra with the same translations, plus a supersymmetric vacuum. | 17–19 | Open |
| **Total** | **100** | | | **3 reviewed supporting points** |

The first score is \(3\), not the lattice score plus \(3\). Tasks 02–05 currently have no physical-model completion credit. Zero soft gluino mass means absence of an explicit symmetry-breaking mass deformation; it does not assert massless physical excitations or prove that the vacuum preserves supersymmetry.

## 13. Next work, in executable order

1. **Complete one superspace gauge and contour prescription — Tasks 02–05.** Start with the ordinary non-background superspace gauge of Bonini–Vian; restore its nonminimal multipliers instead of silently using auxiliary-eliminated transformations. Give the Euclidean contour for every commuting coordinate, all zero-mode/source prescriptions, and the complete regulated action. Check the actual measure under both Weyl supersymmetries and the gauge differential. Deliver either a convergent, compatible prescription or an explicit obstruction in that prescription. A local formal master action alone does not pass.
2. **Replace the failed norm — Tasks 06–07.** Construct a weighted large-field norm containing the complete gauge interaction, and an odd contraction estimate retaining determinant/Pfaffian structure. Prove the multiplication, source differentiation, and scale integration bounds. The new estimate must address the exact quartic small-ball failure and the independent-pair norm growth above; changing a radius without controlling physical source costs does not suffice.
3. **Prove one joint physical interval — Tasks 08–09.** In one common domain, prove the integrated flow exists, its complete output remains admissible, and its quantum gauge and rigid supersymmetry defects obey the same bounds. Track the vacuum factor and all retained zero modes. This is the continuum counterpart of the current C15 question.
4. **Solve the ultraviolet boundary problem — Tasks 10–12.** Impose a physical coupling and zero-soft-mass condition at a finite reference scale, construct the full ultraviolet trajectory, and show every scale remains in the domain. Gaussian fixed-point symmetry alone is insufficient. All integrations and estimates must retain the complete source functional.
5. **Remove the regulators and reconstruct — Tasks 13–20.** Establish the correlation hierarchy, physical limits, positivity, interaction witness, currents, and charge domains. Symmetry of an action is not yet the physical supercharge algebra.

The first missing estimate is now explicit: **membership and stability of the actual unbounded, gauge-fixed supersymmetric density in a norm that controls both the complete interaction and the transported Ward/master insertions uniformly in the cutoff.** Section 6 supplies a comparison theorem, and Sections 9–11 prove why its current hypotheses cannot simply be asserted for the gauge theory.

For genuine constructive precedent, [Duch, arXiv:2403.18562v3](https://arxiv.org/abs/2403.18562v3) constructs Gross–Neveu correlation functions through a direct fixed-point solution of a Polchinski equation. Its bounded-field setting does not resolve the present gauge/large-field obligations. [Ziebell](https://doi.org/10.1007/s00220-023-04821-7) separates rigorous derivation of a regularized functional equation from the convergence and reconstruction needed for a quantum field theory.

## 14. Separate review and exact verification

**Independent scope review, 26 November 2026 — ChatGPT, GPT-6 Astra Pro, agent `frg_milestone_review`, operating for Li Botao.** I independently checked the complete exterior contraction/sign formula, covariance composition, Banach-algebra norm and Picard estimates, logarithmic and Ward-defect bounds, the exact norm-growth and vacuum-shift obstructions, both scalar examples, and the twenty-task weight total. I accept Task 01 at its stated generic supporting-theorem scope: **3/100**. Tasks 02–20 remain open; no actual supersymmetric \(SU(2)\) measure, cutoff-uniform trajectory, continuum quantum theory, or physical supercharge algebra has been established. The attached exact verifier was independently implemented by this review agent. This is an internal AI review, not external human refereeing or formal verification.

**Convention audit — `susy_functional_rg`.** The amended superspace and Wilsonian sections pass within their conditional scope. The audit corrected the distinction between the antifield-shift covariance and interval covariance, the left/right gauge-differential conversion, and the limited zero-mode inference. It also checked the even integration map, compatible orientations, and split rigid generators.

**Author-side mathematical audit — `constructive_frg_audit`.** The analytic estimates and counterexamples were checked, with corrections specifying the closed derivation, the original-algebra commutator bound, the density's generator domain, and real parameters in the logarithmic-zero example. An additional exact symbolic check gave zero for each scalar and exterior residual of the complete density and action flow in Section 10. This author-side check is distinct from the separate scope review above.

Both separate scope and convention reviewers inspected the amendments and confirmed that no blocking corrections remained. The root agent reran the embedded exact verifier. These reviews establish the stated scope of the auxiliary results; they do not certify a physical construction.

The verifier below checks two independently implemented contraction formulas: differentiation followed by its exact exponential, and the signed Wick expansion using recursive Pfaffians. It compares **every one of the 64 exterior basis monomials** for dense six-generator covariances, retaining every resulting source coefficient. It also checks covariance composition, the sharp finite norm witnesses, the quartic coefficient ratios, and the ledger sum. It does not establish any analytic or cutoff-uniform theorem.

The executable is embedded to keep the user-requested deliverable in one independent file. Save the block as `verify_exact_flow.py` and run `python3 -I -B verify_exact_flow.py`.

<!-- BEGIN EXACT VERIFIER -->
```python
#!/usr/bin/env python3
"""Exact finite Gaussian--Grassmann checks; no continuum claim.

Basis masks represent increasing exterior words. Derivatives are left
derivatives; the contraction is sum_{i<j} J[i,j] partial_j partial_i.
All arithmetic is rational, and every source degree is retained.
"""

from fractions import Fraction
from itertools import combinations
from math import factorial


def degree(mask):
    return bin(mask).count("1")


def collect(terms):
    answer = {}
    for mask, value in terms:
        answer[mask] = answer.get(mask, Fraction(0)) + value
    return {mask: value for mask, value in answer.items() if value}


def derivative(polynomial, index):
    bit = 1 << index
    return collect((mask ^ bit, value * (-1) ** degree(mask & (bit - 1)))
                   for mask, value in polynomial.items() if mask & bit)


def contraction(polynomial, covariance):
    return collect((mask, value * entry)
                   for (i, j), entry in covariance.items()
                   for mask, value in derivative(
                       derivative(polynomial, i), j).items())


def exponential_map(polynomial, covariance):
    answer, term, order = dict(polynomial), dict(polynomial), 0
    while term:
        order += 1
        term = {mask: value / order for mask, value in
                contraction(term, covariance).items()}
        answer = collect(list(answer.items()) + list(term.items()))
    return answer


def pfaffian(indices, covariance):
    """Independent recursive signed-pairing definition."""
    if not indices:
        return Fraction(1)
    return sum(((-1) ** (j + 1) * covariance.get(
                (indices[0], indices[j]), Fraction(0)) *
                pfaffian(indices[1:j] + indices[j + 1:], covariance)
                for j in range(1, len(indices))), Fraction(0))


def wick_map(polynomial, covariance, generators):
    """Choose all contracted subsets, leaving every uncontracted source."""
    terms = []
    for mask, value in polynomial.items():
        indices = tuple(i for i in range(generators) if mask & (1 << i))
        for size in range(0, len(indices) + 1, 2):
            for positions in combinations(range(len(indices)), size):
                selected = tuple(indices[p] for p in positions)
                shuffle = (-1) ** sum(p - j for j, p in enumerate(positions))
                remaining = mask ^ sum(1 << i for i in selected)
                terms.append((remaining, value * shuffle *
                              pfaffian(selected, covariance)))
    return collect(terms)


def weighted_norm(polynomial, radius):
    return sum((abs(value) * radius ** degree(mask)
                for mask, value in polynomial.items()), Fraction(0))


def main():
    pairs = list(combinations(range(6), 2))
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
              41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
              89, 97, 101, 103, 107, 109, 113, 127]
    first = {pair: Fraction((-1) ** n * primes[n], primes[n + 1])
             for n, pair in enumerate(pairs)}
    second = {pair: Fraction((-1) ** (n // 2) * primes[30 - n],
                             primes[15 - n])
              for n, pair in enumerate(pairs)}
    combined = {pair: first[pair] + second[pair] for pair in pairs}
    assert all(first.values()) and all(second.values())
    assert pfaffian(tuple(range(6)), first)
    assert pfaffian(tuple(range(6)), second)

    coefficient_checks = 0
    for mask in range(64):
        word = {mask: Fraction(1)}
        direct = exponential_map(word, first)
        independent = wick_map(word, first, 6)
        assert direct == independent, ("Wick", mask)
        coefficient_checks += len(set(direct) | set(independent))
        assert exponential_map(exponential_map(word, first), second) == \
            wick_map(word, combined, 6), ("composition", mask)

    full_sources = {mask: Fraction((-1) ** degree(mask) * (mask + 1), mask + 2)
                    for mask in range(64)}
    assert exponential_map(full_sources, first) == wick_map(full_sources, first, 6)
    assert exponential_map(exponential_map(full_sources, first), second) == \
        wick_map(full_sources, combined, 6)
    print("Dense rational covariance: 15/15 nonzero pairs in each fixture")
    print("Exponential versus independent Wick: 64/64 monomials; "
          + str(coefficient_checks) + " retained coefficients")
    print("Composition: 64/64 monomials and the complete 64-term source polynomial")

    sign_covariance = {(0, 1): Fraction(-7, 5)}
    assert exponential_map({3: Fraction(1)}, sign_covariance) == \
        {3: Fraction(1), 0: Fraction(-7, 5)}
    assert derivative(derivative({3: Fraction(1)}, 0), 1) == {0: Fraction(1)}
    assert derivative(derivative({3: Fraction(1)}, 1), 0) == {0: Fraction(-1)}
    print("Two-generator sign: T(theta_0 theta_1) = theta_0 theta_1 - 7/5")

    radius, sigma, sharp_ratios = Fraction(3, 2), Fraction(-2, 3), []
    for number_of_pairs in (1, 2, 3):
        paired = {(2 * i, 2 * i + 1): sigma * radius ** 2
                  for i in range(number_of_pairs)}
        expected = (1 + abs(sigma)) ** number_of_pairs
        ratios = []
        for mask in range(1 << (2 * number_of_pairs)):
            word = {mask: Fraction(1)}
            ratios.append(weighted_norm(exponential_map(word, paired), radius)
                          / weighted_norm(word, radius))
        assert max(ratios) == expected and ratios[-1] == expected
        sharp_ratios.append(str(expected))
    print("Sharp weighted-l1 operator norms, attained on top words: "
          + ", ".join(sharp_ratios))

    def quartic_coefficient(n):
        return Fraction((-1) ** n * factorial(4 * n),
                        2 ** (2 * n) * factorial(2 * n) * factorial(n))

    for n in range(32):
        ratio = abs(quartic_coefficient(n + 1) / quartic_coefficient(n))
        assert ratio == Fraction((4 * n + 3) * (4 * n + 1), n + 1)
        assert ratio == 16 * n + Fraction(3, n + 1)
    print("Quartic Gaussian coefficient ratios: 32/32 checks of 16*n + 3/(n+1)")

    weights = [3, 5, 5, 4, 5, 5, 4, 6, 5, 8, 10, 7, 5, 6, 7, 5, 2, 2, 3, 3]
    assert len(weights) == 20 and sum(weights) == 100
    print("Milestone ledger: 20 tasks, total weight 100")
    print("PASS: exact finite identities only; no cutoff-uniform or continuum conclusion")


if __name__ == "__main__":
    main()
```
<!-- END EXACT VERIFIER -->

Observed output, exit status zero:

```text
Dense rational covariance: 15/15 nonzero pairs in each fixture
Exponential versus independent Wick: 64/64 monomials; 365 retained coefficients
Composition: 64/64 monomials and the complete 64-term source polynomial
Two-generator sign: T(theta_0 theta_1) = theta_0 theta_1 - 7/5
Sharp weighted-l1 operator norms, attained on top words: 5/3, 25/9, 125/27
Quartic Gaussian coefficient ratios: 32/32 checks of 16*n + 3/(n+1)
Milestone ledger: 20 tasks, total weight 100
PASS: exact finite identities only; no cutoff-uniform or continuum conclusion
```

## 15. Source map and continuation rule

| Source | Precisely used here | Limit of the imported claim |
|---|---|---|
| [Bonini–Vian, hep-th/9802196](https://arxiv.org/abs/hep-th/9802196), Sections 3–4 | Full vector-superfield Wilsonian setup and supersymmetry-compatible scalar cutoff; gauge-restoration boundary conditions | Explicit gauge restoration is perturbative; no nonperturbative gauge measure is imported |
| [Falkenberg–Geyer, hep-th/9802113](https://arxiv.org/abs/hep-th/9802113), Sections 2–4 | Superspace effective-action flow and modified gauge identity as a complementary formulation | A restricted effective-action calculation is not a complete constructive flow |
| [Igarashi–Itoh–Morris, 1904.08231](https://arxiv.org/abs/1904.08231), equations (2.1), (2.6), (2.15), (2.16), Appendices A.1–A.2 | Matched Wilsonian action/antifield conventions, regulated master equation, and its flow compatibility | Demonstrated perturbatively; a Gaussian endpoint does not fix full interacting boundary data |
| [Mnev, Section 3.1.5](https://user.math.uzh.ch/cattaneo/mnev_h.pdf) | Batalin–Vilkovisky integration and transport of the master equation | Convergence, cycles, and boundary conditions must be proved in the physical application |
| [Duch, 2403.18562v3](https://arxiv.org/abs/2403.18562v3) | Existence of a direct constructive functional-flow strategy in another model | Does not establish the non-Abelian bosonic gauge estimates |
| [Ziebell, Communications in Mathematical Physics 403 (2023)](https://doi.org/10.1007/s00220-023-04821-7) | Separation of regularized flow, cutoff convergence, and physical reconstruction | Scalar-field setting |

Future sessions should read this file and live Issue 170, inspect current `main`, and continue from the updated obligations in Section 19, retaining the original plan in Section 13. Preserve the exact counterexamples. Reassess the score only against the full criteria in Section 12, with a distinct scope review. A publication or merge does not itself establish an existence theorem.


## 16. Euclidean gauge charts, residual modes, and commuting-ghost contours

Internal research analysis, 26 November 2026. No claim that Task 02 is complete; the independent score remains 3/100.

### 16.1 Scope and Euclidean convention

The results below test a necessary part of an actual Euclidean superspace prescription. The full vector superfield, its source dependence, ghosts, nonminimal multipliers, and antifields remain part of the intended theory. No physical superfield is expanded or discarded. A family of flat background connections is used to test gauge-chart compatibility; the fluctuation spectrum in this test contains every Fourier mode.

For an explicit Euclidean superspace convention, use Kadoh–Ukita, *Supersymmetric gradient flow in N=1 SYM*, [arXiv:1812.02351v2](https://arxiv.org/pdf/1812.02351), Section 3.1 and Appendix B. Their two Weyl spinors are independent in Euclidean signature; the Wick rotation also rotates the auxiliary-field contour. Their unrestricted Euclidean vector superfield has an explicitly specified real bosonic contour before gauge fixing. Their Euclidean sigma matrices are

\[
(\sigma_\mu)_{a\dot a}=(-i\mathbf1,\sigma_i)_{a\dot a},
\qquad
(\bar\sigma_\mu)^{\dot a a}=(-i\mathbf1,-\sigma_i)^{\dot a a}.
\]

The paper supplies a useful classical contour convention and exact superfield algebra; it does not supply the globally convergent ghost/auxiliary integral needed here. Its normalization must not be combined silently with Bonini–Vian's different superfield normalization. Gradient flow in that paper is not the Wilsonian integration flow of this project.

The bosonic connection convention in the following test is

\[
D_\mu=\partial_\mu+i[A_\mu,\,\cdot\,].
\]

The coupling is outside this connection. This is only a convention for the test and does not fix the still-missing complete superspace action.

### 16.2 Exact flat-background gauge identifications

Take a rectangular Euclidean four-torus with side lengths \(L_\mu>0\), \(\mu=0,1,2,3\). Let \(H=\operatorname{diag}(1,-1)\). For four real dimensionless holonomy coordinates \(a_\mu\), take

\[
A_\mu=\frac{a_\mu}{L_\mu}H.
\]

Every one of these connections obeys

\[
F_{\mu\nu}=0,\qquad \partial_\mu A_\mu=0.
\]

For an integer four-vector \(m\), the periodic, based gauge transformation

\[
U_m(x)=\exp\!\left[-2\pi i H\sum_{\mu=0}^3\frac{m_\mu x_\mu}{L_\mu}\right]
\]

satisfies \(U_m(0)=\mathbf1\) and

\[
A_\mu^{U_m}
=U_mA_\mu U_m^{-1}+i(\partial_\mu U_m)U_m^{-1}
=\frac{a_\mu+2\pi m_\mu}{L_\mu}H.
\]

Thus \(a\) and \(a+2\pi m\) are gauge equivalent already under the based gauge subgroup. Quotienting by that subgroup leaves a residual constant \(SU(2)\) action; quotienting by this residual action additionally identifies \(a\) with \(-a\) through the Weyl transformation. This explicit family already shows why a single ordinary Lorenz condition is not a globally unique gauge prescription. It does **not**, by itself, prove divergence of the complete field integral: the flat family is not being substituted for that integral.

On a charged adjoint direction satisfying \([H,\,\cdot\,]=\pm2(\,\cdot\,)\), the complete Fourier spectrum of the covariant Laplacian is

\[
s_{n,\pm}(a)
=\sum_{\mu=0}^3\left(\frac{2\pi n_\mu\pm2a_\mu}{L_\mu}\right)^2,
\qquad n\in\mathbb Z^4.
\]

The neutral adjoint direction has

\[
s_{n,0}=\sum_{\mu=0}^3\left(\frac{2\pi n_\mu}{L_\mu}\right)^2.
\]

Conjugation by \(U_m\) sends the charged Fourier label to \(n\mp2m\), and the exact identity

\[
2\pi(n_\mu\mp2m_\mu)\pm2(a_\mu+2\pi m_\mu)
=2\pi n_\mu\pm2a_\mu
\]

proves the spectral gluing. No spinor index is affected by this color/momentum calculation.

For context on gauge copies, torus boundary identifications, and their supersymmetric relevance, see van Baal, *More (Thoughts on) Gribov Copies*, [Nuclear Physics B 369 (1992) 259–275](https://doi.org/10.1016/0550-3213(92)90386-P), and the author's [publication/source page](https://www.lorentz.leidenuniv.nl/research/vanbaal/DECEASED/HOME/publ.html). The displayed four-torus calculation here is direct.

#### 16.2.1 Kernel rank changes

The neutral \(n=0\) mode is covariantly constant for every \(a\). A charged zero mode exists precisely when

\[
2\pi n_\mu\pm2a_\mu=0\quad\text{for every }\mu,
\]

equivalently \(a\in\pi\mathbb Z^4\). Within \([0,2\pi)^4\), these are the 16 central-holonomy points. The complexified adjoint scalar kernel has dimension one away from these points and dimension three at them. Equivalently the real adjoint scalar kernel has the same respective real dimensions. The extra modes can have nonzero ordinary Fourier labels; they are covariantly constant. This is a rank change of the full periodic adjoint scalar block. Infinitesimal parameters of the based gauge group vanish at the basepoint and have no nonzero covariantly constant kernel. Those gauge-domain conditions must be distinguished from the complete scalar fluctuation space; the latter modes are not deleted.

### 16.3 Exact obstruction to identical flat-momentum Gaussian charts

Let

\[
p_n^2=\sum_\mu(2\pi n_\mu/L_\mu)^2,
\qquad K_\Lambda(p_n)=\exp[-(p_n^2/\Lambda^2)^2].
\]

A scalar profile attached to bare \(p_n\) transforms into the profile at \(p_{n\mp2m}\); generally the two differ. On a charged \(n=0\) mode the absolute discrepancy is

\[
1-\exp\!\left[-\frac{\left(\sum_\mu(4\pi m_\mu/L_\mu)^2\right)^2}{\Lambda^4}\right].
\]

Every finite nonzero shift gives a number strictly between zero and one, and the supremum over integer shifts is one. Equivalently, on the complete adjoint scalar space,

\[
\sup_{m\in\mathbb Z^4}
\left\|U_m^{-1}K_\Lambda(-\partial^2)U_m
-K_\Lambda(-\partial^2)\right\|=1.
\]

For the upper bound, each conjugate is a positive contraction. For the lower bound, use the charged constant mode and let \(|m|\) increase. The supremum is approached, not attained by a finite shift. It is independent of the gauge coupling.

**Exact scope:** this obstructs naively gluing identical bare-momentum Gaussian charts on the gauge quotient. It is not a no-go theorem for gauge-noninvariant Wilsonian regulators. A different possibility is to retain exact regulator-dependent transition data, the modified master identity, and the boundary/transition corrections, and prove their compatibility and eventual removal. Background covariance is a candidate repair, not a universally forced choice.

### 16.4 A positive, trace-class covariant scalar shell without a zero-mode inverse

For \(s\geq0\), define the full shell multiplier

\[
f_{\Lambda,\Lambda_0}(s)
=s\int_{\Lambda_0^{-4}}^{\Lambda^{-4}}e^{-u s^2}\,du
=\begin{cases}
\displaystyle\frac{e^{-s^2/\Lambda_0^4}-e^{-s^2/\Lambda^4}}{s},&s>0,\\
0,&s=0.
\end{cases}
\]

The integral formula shows that \(f\) is entire as a function of \(s\), with no division by the zero eigenvalue. For \(\Lambda<\Lambda_0\), it is positive at every \(s>0\). Define

\[
f_{\Lambda,\Lambda_0}(-D_A^2)
\]

by spectral functional calculus on the **entire** adjoint scalar space. It is zero on covariantly constant shell fluctuations; those modes remain retained external variables of the full problem. This does not erase their final integration or source dependence.

Gauge covariance follows exactly from

\[
-D_{A^U}^2=U(-D_A^2)U^{-1},
\qquad
f(-D_{A^U}^2)=Uf(-D_A^2)U^{-1}.
\]

In particular, it gives the gluing in Section 16.2. Covariance addition at a fixed background follows by subtracting exponentials, so those successive shells compose without changing any mode count. Changing the background between physical steps requires a separate transition and split-identity argument. The smooth multiplier also passes continuously through the kernel rank-change points; the high-shell covariance has no singularity there.

#### 16.4.1 Uniform operator norm and scale derivative

For \(u>0\), elementary differentiation gives

\[
\sup_{s\geq0}s e^{-u s^2}=\frac{1}{\sqrt{2eu}}.
\]

Therefore, uniformly in all the holonomies,

\[
\boxed{
\left\|f_{\Lambda,\Lambda_0}(-D_A^2)\right\|
\leq\sqrt{\frac2e}\left(\frac1{\Lambda^2}-\frac1{\Lambda_0^2}\right).
}
\]

With \(t=\log(\Lambda_0/\Lambda)\),

\[
\partial_t f_{\Lambda,\Lambda_0}(s)
=\frac{4s}{\Lambda^4}e^{-s^2/\Lambda^4},
\qquad
\left\|\partial_t f_{\Lambda,\Lambda_0}(-D_A^2)\right\|
\leq 2\sqrt{\frac2e}\,\Lambda^{-2}.
\]

The covariance and its scale derivative are positive operators. These are exact inequalities, not expansions.

#### 16.4.2 Uniform trace bound on the complete flat-background spectrum

For \(x\geq0\),

\[
x e^{-x^2+x}\leq1,
\]

because its logarithm has its unique maximum at \(x=1\). Thus

\[
0\leq f_{\Lambda,\Lambda_0}(s)
\leq(\Lambda^{-4}-\Lambda_0^{-4})\Lambda_0^2
e^{-s/\Lambda_0^2}.
\]

For each shifted one-dimensional momentum sum, Poisson summation gives

\[
\sum_{n\in\mathbb Z}
e^{-(2\pi n+\delta)^2/(L^2\Lambda_0^2)}
\leq\sum_{n\in\mathbb Z}e^{-(2\pi n)^2/(L^2\Lambda_0^2)}
\leq1+\frac{L\Lambda_0}{2\sqrt\pi}.
\]

The first inequality follows by bounding each cosine in the dual sum by one. For the second, bound the decreasing positive Gaussian sum on the positive integers by its integral on the positive real axis. Summing all three adjoint color directions therefore yields

\[
\boxed{
\operatorname{Tr}f_{\Lambda,\Lambda_0}(-D_A^2)
\leq
3(\Lambda^{-4}-\Lambda_0^{-4})\Lambda_0^2
\prod_{\mu=0}^3
\left(1+\frac{L_\mu\Lambda_0}{2\sqrt\pi}\right).
}
\]

This proves a positive trace-class covariance on the real Hilbert space of square-integrable adjoint scalar fields, uniformly over the flat holonomy family. It defines an actual centered Gaussian probability measure there, including its degenerate directions. The constants visibly depend on cutoff and volume; no uniform continuum or infinite-volume claim is made.

**Limit:** a scalar covariant shell is not the full superspace covariance. Completing it requires the entire background supermultiplet, the split Ward identity, quantum gauge identity, ghost sectors (including extra ghosts if the chosen background gauge requires them), and compatible contours. Background covariance alone is neither quantum gauge invariance nor rigid supersymmetry of the complete integral.

### 16.5 A precise failed ghost-contour class and a per-mode repair

The Faddeev–Popov superfields in Bonini–Vian, [hep-th/9802196, Section 3](https://arxiv.org/pdf/hep-th/9802196), are Grassmann odd and chiral/antichiral. Their Weyl-spinor coordinates are consequently commuting. This observation does not expand or discard the full superfields; it identifies a necessary convergence test on their even integration directions. The massless free chiral kinetic term supplies a first-order momentum block on these commuting spinors. Ghost/antighost species may mix, but the complete free spinor block obeys

\[
M(-p)=-M(p).
\]

Here \(M(p)^{\dot a a}\) includes the intact Weyl-spinor indices and, when needed, ghost-species labels. Multiplication by the real scalar even profile \(K_\Lambda(p)^{-1}\) preserves this identity.

#### 16.5.1 Fixed local conjugation graphs cannot give absolute convergence

Test the class of contours

\[
\bar\beta_{\dot a}(-p)
=(\beta_b(p))^\dagger H^b{}_{\dot a},
\]

where the commuting Weyl-spinor variables \(\beta_a\) and \(\bar\beta_{\dot a}\) are otherwise independent, and the fixed invertible matrix \(H\) is independent of momentum. This encompasses the naive local complex-conjugate contour and fixed rotations of it within this spinor block.

The Hermitian part of its quadratic form is

\[
\frac12[H M(p)+(H M(p))^\dagger].
\]

At \(-p\) this is its negative. Absolute convergence of a complex commuting Gaussian on such a graph requires this Hermitian form to be positive definite. A Hermitian form and its negative cannot both be positive definite. If it is singular, the corresponding undamped direction also prevents absolute convergence. Hence this entire fixed, local graph-contour class fails already at the massless free ghost-spinor level.

This is not a theorem against arbitrary contours, massive regulators, contours coupling different sectors, or a completed superspace integral. It is an exact obstruction to promoting the naive Wick-rotated, local conjugation prescription to the required convergent Gaussian measure.

#### 16.5.2 Explicit polar contour and its determinant phase

At an invertible momentum block, take the polar decomposition

\[
M(p)=U(p)|M(p)|,
\qquad |M(p)|=(M(p)^\dagger M(p))^{1/2}>0.
\]

The contour

\[
\bar\beta(-p)=\beta(p)^\dagger U(p)^\dagger
\]

makes the exponent exactly

\[
\bar\beta(-p)M(p)\beta(p)
=\beta(p)^\dagger|M(p)|\beta(p)>0
\]

away from \(\beta=0\). With a holomorphic volume form normalized so that the positive identity Gaussian equals one, the induced contour Jacobian must be retained. The complete Gaussian normalization is

\[
\boxed{
\frac{\det U(p)^\dagger}{\det|M(p)|}
=\frac{1}{\det M(p)}.
}
\]

Thus the prescription has not replaced a determinant by its absolute value. The Weyl-spinor indices are paired by the polar unitary map, not expanded or discarded.

This is an actual finite internal-matrix Gaussian construction for each invertible block. It is generally nonlocal in position, depends on a background in the covariant version, and is not defined by this formula at a zero eigenvalue. Zero modes therefore remain residual variables. A smooth covariance can have a regular zero-mode limit while its polar unitary or logarithmic action has no such limit.

Proving simultaneous full-superfield supersymmetry and gauge identities requires the actual contour deformation/Jacobian argument, not just formal invariance of the action. Interactions can invalidate Gaussian convergence along a contour that works for the quadratic form. Infinite products require a regulated normalization. None of these additional statements is imported here.

### 16.6 Concrete next prescription to test

Use a full background-superfield formulation, with the real bosonic background contour and independent Euclidean Weyl spinors fixed by one convention. Test scalar covariance blocks by the entire spectral window in Section 16.4. For commuting ghost-spinor Gaussian blocks, use covariant polar contours while retaining their determinant phases and residual kernels. Include every ghost/auxiliary field required by that chosen background gauge. Construct the exact source-dependent transitions between charts, including the rank-change strata.

There are two valid strategic branches: establish background-covariant transitions and the split identity, or retain the original gauge-breaking regulator and explicitly control its modified transition and master data. The first missing assertion in either branch is now concrete: **the complete interacting superspace integral, with all contour Jacobians and residual sectors, must exist and satisfy both identities on a common domain.** The scalar Gaussian and per-mode ghost constructions above do not prove that assertion.

## 17. Full-source Pfaffian bounds and free-gluino constants

### Scope and status

This is an auxiliary mathematical contribution to the functional route, dated 26 November 2026. It replaces the fixed-radius, mode-count-dependent exterior estimate by a complete Gaussian integration estimate between two source radii. Every source coefficient and every interaction degree is retained. The estimate is proved below for an arbitrary antisymmetric covariance admitting the specified Gram factorization, including degenerate covariances.

An explicit factorization and its constants are established for the free physical gluino shell at trivial background. The full unrestricted-vector-superfield gauge/ghost/auxiliary covariance has not been supplied or bounded. In particular, Grassmann-odd ghost superfields have commuting spinor coordinates; the estimates here do not supply their integration contours or convergence. No nonzero interacting physical normalization or continuum supersymmetric Yang–Mills measure is claimed.

### 17.1 Gram bound for complete Majorana moments

Let \(J_{ij}=-J_{ji}\) be a complex antisymmetric covariance on a countable set of odd generators. Suppose a complex Hilbert space and two vector families satisfy

\[
J_{ij}=\langle f_i,g_j\rangle,\qquad
\|f_i\|\leq\gamma,\qquad \|g_i\|\leq\gamma.
\]

The Hilbert inner product is conjugate-linear in its first argument. The covariance itself is not assumed positive, real, or invertible.

For every finite subset \(S\) with \(|S|=2r\),

\[
\boxed{|\operatorname{Pf}J_S|\leq\gamma^{2r}.}
\]

Indeed, the Gram determinant inequality gives

\[
|\det J_S|
\leq\prod_{i\in S}\|f_i\|\|g_i\|
\leq\gamma^{4r}.
\]

The polynomial identity \((\operatorname{Pf}J_S)^2=\det J_S\) proves the claim. The determinant inequality follows by writing the determinant as the Hilbert exterior-product inner product and applying Cauchy–Schwarz and the exterior-product norm bound. No expansion into separately bounded pairings is used.

More generally, put

\[
\gamma_i=\sqrt{\|f_i\|\|g_i\|}.
\]

Then

\[
|\operatorname{Pf}J_S|\leq\prod_{i\in S}\gamma_i.
\]

This variable-radius version is useful for distinct field species and derivative insertions. A retained external source with a zero covariance row and column can have \(f_i=g_i=0\), hence \(\gamma_i=0\).

The standard Gram mechanism is reviewed and proved for constructive fermionic expectations in [Giuliani–Mastropietro–Rychkov, Appendix D.1](https://arxiv.org/html/2008.04361v4). The present Pfaffian statement follows from that inequality and the displayed polynomial identity. Bounds for connected fermionic quantities require further structure; see [Salmhofer–Wieczerkowski](https://arxiv.org/abs/math-ph/9909002).

### 17.2 Complete source-radius theorem

For a finite increasing subset \(I\), let \(\psi_I\) be the ordered product of its generators. At radius \(\rho>0\), use the complete coefficient norm

\[
\|F\|_\rho=\sum_I |F_I|\rho^{|I|},
\qquad F=\sum_I F_I\psi_I.
\]

The sum runs over every finite subset; there is no maximal degree. Complete the finite polynomials in this norm.

Let \(\mathcal G_J\) be normalized algebraic Gaussian integration: expand \(F(\psi+\eta)\), retain every external \(\psi\), and replace each even product of the integrated variables \(\eta\) by the Pfaffian of its covariance minor. Odd integrated products have expectation zero, and the expectation of one is one. The signs are those of the ordered exterior product.

For a word of length \(n\), the complete Wick formula and the preceding Pfaffian bound imply

\[
\begin{aligned}
\|\mathcal G_J\psi_I\|_\rho
&\leq
\sum_{r=0}^{\lfloor n/2\rfloor}
\binom n{2r}\gamma^{2r}\rho^{n-2r}\\
&\leq(\rho+\gamma)^n.
\end{aligned}
\]

The first sum enumerates choices of integrated generators. Its Pfaffian already includes all their pairings, with cancellations intact.

Multiplying by \(|F_I|\) and summing proves

\[
\boxed{\|\mathcal G_JF\|_\rho\leq\|F\|_{\rho+\gamma}.}
\]

Thus Gaussian integration extends continuously from radius \(\rho+\gamma\) to radius \(\rho\), with operator norm at most one, independently of the number of generators. The theorem needs no summability assumption on \(\sum_{i<j}|J_{ij}|\).

For individual positive source radii \(\rho_i\), replace the word weight by \(\prod_{i\in I}\rho_i\). The identical proof gives

\[
\|\mathcal G_JF\|_{(\rho_i)}
\leq
\|F\|_{(\rho_i+\gamma_i)}.
\]

Sources with zero covariance lose no radius.

This resolves the earlier fixed-radius norm growth by spending input source radius. It does not contradict the exact fixed-radius norm \((1+|\sigma|/\rho^2)^m\) for \(m\) independent covariance pairs.

#### Mixed bosonic coefficient norm

If each coefficient depends on a bosonic argument \(x\) in a Hilbert space, the same proof works for

\[
\|F\|_{a,\rho}
=\sum_I \rho^{|I|}
 \sup_x e^{-a\|x\|^2}|F_I(x)|.
\]

Specifically,

\[
\boxed{
\|\mathcal G_JF\|_{a,\rho}
\leq \|F\|_{a,\rho+\gamma}.
}
\]

The sum of coefficient suprema makes finite-word approximation valid in this norm. This is stronger than assuming only a supremum of the pointwise coefficient sum.

At positive \(a\), multiplication adds bosonic weight exponents:

\[
\|FG\|_{a+b,\rho}
\leq\|F\|_{a,\rho}\|G\|_{b,\rho}.
\]

It does not follow that exponentiating an arbitrary interaction of finite \(\|\cdot\|_{a,\rho}\) norm gives a density of finite norm at that same \(a\). Density membership must be proved separately using the actual bosonic stability.

### 17.3 Generator estimates and covariance-time analyticity

Use the left-derivative convention

\[
\Delta_J=\sum_{i<j}J_{ij}
\frac{\partial^l}{\partial\psi_j}
\frac{\partial^l}{\partial\psi_i},
\]

so its action on \(\psi_i\psi_j\), for \(i<j\), is \(J_{ij}\).

For \(\delta>0\), the pair bound \(|J_{ij}|\leq\gamma^2\) gives

\[
\boxed{
\|\Delta_JF\|_\rho
\leq\frac{\gamma^2}{\delta^2}\|F\|_{\rho+\delta}.
}
\]

For a word of length \(n\), the coefficient bound is

\[
\binom n2\gamma^2\rho^{n-2}
\leq\frac{\gamma^2}{\delta^2}(\rho+\delta)^n,
\]

which proves it without a mode sum.

There is a stronger all-orders version. Since \(\Delta_J^r/r!\) contracts exactly \(2r\) generators and their complete pairing sum is a Pfaffian,

\[
\boxed{
\left\|\frac{\Delta_J^r}{r!}F\right\|_\rho
\leq\frac{\gamma^{2r}}{\delta^{2r}}
\|F\|_{\rho+\delta}.
}
\]

Consequently, if \(z\) is a complex covariance multiplier with
\(|z|\gamma^2<\delta^2\), the series for \(\mathcal G_{zJ}\) converges as a map from radius \(\rho+\delta\) to radius \(\rho\). The direct radius theorem also gives

\[
\|\mathcal G_{zJ}F\|_\rho
\leq\|F\|_{\rho+\sqrt{|z|}\gamma}.
\]

For \(0\leq t\gamma^2\leq\delta^2\), a direct subset estimate improves the elementary geometric-series remainder bounds:

\[
\|\mathcal G_{tJ}F-F\|_\rho
\leq
\frac{t\gamma^2}{\delta^2}\|F\|_{\rho+\delta},
\]

\[
\|\mathcal G_{tJ}F-F-t\Delta_JF\|_\rho
\leq
\left(\frac{t\gamma^2}{\delta^2}\right)^2
\|F\|_{\rho+\delta}.
\]

For example, in the second estimate sum only subsets of size at least four, factor out \((t\gamma^2/\delta^2)^2\), and bound the remaining positive binomial sum by \((\rho+\delta)^n\).

These are covariance-time estimates. They do not assert analyticity in the coupling of an unbounded bosonic interaction.

### 17.4 Composition without accumulating infinitesimal radius losses

Suppose \(J=J^{(1)}+\cdots+J^{(N)}\), with Gram constants \(\gamma_1,\ldots,\gamma_N\). Taking the direct sum of the corresponding Hilbert spaces gives a Gram representation of the sum with

\[
\|f_i\|^2\leq\sum_{\ell=1}^N\gamma_\ell^2,
\qquad
\|g_i\|^2\leq\sum_{\ell=1}^N\gamma_\ell^2.
\]

Therefore

\[
\boxed{
\|\mathcal G_{J^{(N)}}\cdots\mathcal G_{J^{(1)}}F\|_\rho
=\|\mathcal G_JF\|_\rho
\leq
\|F\|_{\rho+\sqrt{\sum_{\ell=1}^N\gamma_\ell^2}}.
}
\]

The first equality is the exact covariance-addition identity, understood on a common admissible domain. It follows for words from complete Wick contraction or commuting even differential contraction operators, then extends by the radius bound.

One must apply the bound to the combined covariance. Iterating the weaker source-radius losses separately would produce \(\sum_\ell\gamma_\ell\), which can diverge for infinitesimal shells even when \(\sum_\ell\gamma_\ell^2\) stays finite.

For precision, establish composition first on finite polynomials or on the intersection of all positive-radius spaces, where the separate operations have a common domain. The combined covariance bound then defines a continuous extension of that composite. Membership only at radius \(\rho+\sqrt{\sum_\ell\gamma_\ell^2}\) does not, by itself, establish that every intermediate density belongs to the larger radii needed for a separately estimated step. No such intermediate-domain claim is made here.

On the intersection of the coefficient spaces for all positive radii, the Gaussian maps form a continuous family with exact composition. This is a useful domain for complete external-source densities, but physical interaction membership is still a separate question.

### 17.5 Continuum coefficient measures: what replaces the countable index algebra

The previous countable coefficient algebra does not automatically contain a continuum local vertex. For a continuum label space \(X\), including spacetime and finite internal labels, one can instead use antisymmetric finite complex Borel measures \(\mu_n\) on \(X^n\), with the convention

\[
F(\psi)=\sum_{n=0}^\infty\frac1{n!}
\int_{X^n}\psi(x_1)\cdots\psi(x_n)\,d\mu_n(x_1,\ldots,x_n),
\]

and norm

\[
\|F\|_\rho=\sum_{n=0}^\infty
\frac{\rho^n}{n!}\|\mu_n\|_{\mathrm{TV}}.
\]

Here \(\|\cdot\|_{\mathrm{TV}}\) is total variation. All degrees are included. Ordinary Grassmann multiplication is implemented by the complete signed shuffle sum of coefficient measures; its \(\binom{n+m}{n}\) terms, together with the factorial convention, give submultiplicativity.

Assume the antisymmetric kernel \(J(x,y)\) is measurable, has the Gram factorization with uniform vector bound \(\gamma\), and every contraction is measurable. For smooth shell kernels these conditions hold in the free example below. Contracting an even subset of \(2r\) arguments is integration against its Pfaffian, bounded by \(\gamma^{2r}\). Thus the total-variation norm of the degree-\(n\) contribution is bounded by the same binomial sum, and

\[
\boxed{\|\mathcal G_JF\|_\rho\leq\|F\|_{\rho+\gamma}}
\]

holds on this continuum kernel space as well.

Ordinary local vertices without derivatives on odd fields are represented by measures supported on coincident spacetime arguments, provided their coefficient is integrable on the chosen finite volume. They need not be replaced by discrete point labels.

Derivatives of delta distributions are not finite-total-variation measures. Derivative vertices and arbitrary composite insertions therefore require an explicitly extended jet/kernel norm or an integration-by-parts domain. Their membership is not implied by the measure-space statement. The free shell derivative moments below supply relevant constants, not a complete hierarchy theorem.

### 17.6 Free physical gluino: explicit Fourier Gram factorization

This section concerns only the canonically normalized physical free gluino on the trivial background. Its free kinetic normalization is fixed by the symbol norm \(1/|p|\); it must be compared explicitly with the different prefactors of a chosen full superspace action. The complex Euclidean spinor variables are kept independent; no Euclidean Majorana reality condition or component expansion of the action is imposed.

Use a Euclidean spinor inner product for which the Dirac matrices are Hermitian and a unitary charge-conjugation matrix \(\mathcal C\) obeys

\[
\mathcal C^T=-\mathcal C,\qquad
\mathcal C\gamma^\mu\mathcal C^{-1}=-(\gamma^\mu)^T.
\]

The canonically normalized free covariance is

\[
\widehat J_0(p)=
\frac{-i\gamma^\mu p_\mu}{p^2}\mathcal C^{-1},
\qquad p\ne0.
\]

Its operator norm is \(1/|p|\), because

\[
(\gamma^\mu p_\mu)^2=p^2\,1,
\qquad
\|\gamma^\mu p_\mu\|=|p|.
\]

The displayed charge-conjugation relations give
\(\widehat J_0(p)^T=\widehat J_0(p)=-\widehat J_0(-p)\), hence an antisymmetric spacetime covariance. The adjoint color factor is the identity; operator-norm estimates introduce no factor equal to the number of spinor or adjoint components.

With the exact cutoff profile in the route note, let

\[
\chi_{\Lambda,\Lambda_0}(p)
=e^{-|p|^4/\Lambda_0^4}-e^{-|p|^4/\Lambda^4},
\qquad 0<\Lambda\leq\Lambda_0.
\]

This is nonnegative. The shell symbol has the form

\[
\widehat J_{\Lambda,\Lambda_0}(p)
=\frac{\chi_{\Lambda,\Lambda_0}(p)}{|p|}\,U(p),
\qquad \|U(p)\|=1,
\]

where \(U(p)\) is the spinor/charge-conjugation polar factor, tensored with the adjoint identity. Its value at \(p=0\) is defined as zero by the continuous shell extension. Thus the retained zero-mode arguments are not integrated by this shell.

For a unit internal vector \(u\) at spacetime point \(x\), choose Fourier Gram vectors

\[
f_{x,u}(p)=
e^{-ipx}
\sqrt{\frac{\chi_{\Lambda,\Lambda_0}(p)}{|p|}}\,
U(p)^\dagger u,
\]

\[
g_{y,v}(p)=
e^{-ipy}
\sqrt{\frac{\chi_{\Lambda,\Lambda_0}(p)}{|p|}}\,
v.
\]

The Hilbert measure is \(d^4p/(2\pi)^4\). Their inner product is

\[
\langle f_{x,u},g_{y,v}\rangle
=
\int\frac{d^4p}{(2\pi)^4}
e^{ip(x-y)}
u^\dagger\widehat J_{\Lambda,\Lambda_0}(p)v.
\]

Their squared norms are at most the same exact scalar integral:

\[
\begin{aligned}
\gamma_{\Lambda,\Lambda_0}^2
&=
\int\frac{d^4p}{(2\pi)^4}
\frac{\chi_{\Lambda,\Lambda_0}(p)}{|p|}\\
&=\frac{1}{8\pi^2}
\int_0^\infty r^2
\left(e^{-r^4/\Lambda_0^4}-e^{-r^4/\Lambda^4}\right)\,dr\\
&=\boxed{
\frac{\Gamma(3/4)}{32\pi^2}
\left(\Lambda_0^3-\Lambda^3\right).
}
\end{aligned}
\]

Here \(\Gamma\) is Euler's gamma function, defined by
\(\Gamma(z)=\int_0^\infty s^{z-1}e^{-s}\,ds\) for positive \(z\). The last equality follows from \(s=r^4/\Lambda^4\) in each radial integral.

For \(t=\log(\Lambda_0/\Lambda)\), the scale derivative has Gram bound

\[
\boxed{
\gamma_{\partial_tJ}^2
=\frac{3\Gamma(3/4)}{32\pi^2}\Lambda^3.
}
\]

It follows either by differentiating the exact integrated result or directly from the nonnegative multiplier
\(4(|p|/\Lambda)^4e^{-|p|^4/\Lambda^4}/|p|\).

For a fixed scale ratio \(\Lambda_0=b\Lambda\), \(b\geq1\),

\[
\frac{\gamma_{\Lambda,b\Lambda}}{\Lambda^{3/2}}
=
\sqrt{\frac{\Gamma(3/4)}{32\pi^2}(b^3-1)}.
\]

This is the expected engineering-dimension-compatible radius loss for a gluino field of dimension \(3/2\). The unrescaled radius still diverges when \(\Lambda_0\) tends to infinity with \(\Lambda\) fixed; renormalized multi-scale control has not thereby been proved.

#### Derivative insertions

Multiplying a Gram vector by a product of \(m\) momentum coordinates has squared norm bounded by the radial moment

\[
\boxed{
\int\frac{d^4p}{(2\pi)^4}
|p|^{2m}
\frac{\chi_{\Lambda,\Lambda_0}(p)}{|p|}
=
\frac{\Gamma((3+2m)/4)}{32\pi^2}
\left(\Lambda_0^{3+2m}-\Lambda^{3+2m}\right).
}
\]

This is finite for every nonnegative integer \(m\). An all-derivative norm must nevertheless account for these increasing constants; finiteness at each order is not a uniform bound on the entire hierarchy.

### 17.7 Exact finite-volume constant and a uniform bound

On a periodic four-torus of side \(L>0\) at trivial holonomy, use every momentum \(p=2\pi n/L\), \(n\in\mathbb Z^4\), and retain the zero mode as above. Fourier integration becomes a sum. The exact Gram constant is

\[
\boxed{
\gamma_{L;\Lambda,\Lambda_0}^2
=\frac1{L^4}
\sum_{n\in\mathbb Z^4\setminus\{0\}}
\frac{
e^{-|2\pi n/L|^4/\Lambda_0^4}
-e^{-|2\pi n/L|^4/\Lambda^4}
}{|2\pi n/L|}.
}
\]

All nonzero momenta remain in this absolutely convergent sum. For every \(L>0\),

\[
\boxed{
\gamma_{L;\Lambda,\Lambda_0}^2
\leq
\frac{10\Gamma(3/4)}{\pi^4}\Lambda_0^3.
}
\]

Proof: set \(a=2\pi/(L\Lambda_0)\). The number of lattice vectors with maximum-coordinate norm \(k\) is

\[
(2k+1)^4-(2k-1)^4=64k^3+16k.
\]

On that set, \(|n|\geq k\), so dropping the lower-cutoff exponential gives

\[
\gamma_{L;\Lambda,\Lambda_0}^2
\leq\frac{\Lambda_0^3a^3}{16\pi^4}
\sum_{k=1}^\infty(64k^2+16)e^{-(ak)^4}.
\]

For \(x\in[k,k+1]\), \(x\geq k\) and \(x\leq2k\), hence

\[
k^2e^{-(ak)^4}
\leq x^2e^{-(ax/2)^4}.
\]

Integrating over these unit intervals yields

\[
\sum_{k=1}^\infty k^2e^{-(ak)^4}
\leq\int_0^\infty x^2e^{-(ax/2)^4}\,dx
=\frac{2\Gamma(3/4)}{a^3}.
\]

Using \(64k^2+16\leq80k^2\) proves the bound.

There is also a finite-interval bound that vanishes with the interval. The exact inequality

\[
4z^4e^{-z^4}\leq\frac8e e^{-z^4/2},
\qquad z\geq0,
\]

follows by maximizing \(4u e^{-u/2}\) at \(u=2\). Applying the preceding sum estimate at upper scale \(2^{1/4}\Lambda\) gives

\[
\gamma_{\partial_tJ,L}^2
\leq
\frac{80\,2^{3/4}\Gamma(3/4)}{e\pi^4}\Lambda^3.
\]

Integration over the scale interval then gives the explicit uniform bound

\[
\boxed{
\gamma_{L;\Lambda,\Lambda_0}^2
\leq
\frac{80\,2^{3/4}\Gamma(3/4)}{3e\pi^4}
\left(\Lambda_0^3-\Lambda^3\right).
}
\]

These constants are not asserted optimal. They are independent of \(L\) and of any mode count. The exact Riemann-sum expression tends to the infinite-volume integral as \(L\) tends to infinity at fixed positive shell scales.

#### Exact extension to commuting flat holonomies, with explicit volume dependence

A bound solely proportional to \(\Lambda^3\), uniform over all torus sizes and all holonomies, would be false. Let a holonomy shift put one momentum at \(|p|=\Lambda\), and take \(\Lambda_0=b\Lambda\) with \(b>1\). Its contribution to the Gram sum is exactly

\[
\frac{e^{-b^{-4}}-e^{-1}}{L^4\Lambda}.
\]

For \(L\Lambda\) tending to zero, division by \(\Lambda^3\) diverges. A holonomy-uniform estimate must impose a lower bound on \(L\Lambda\) or retain a finite-volume term.

The following explicit estimate supplies the latter. On a rectangular torus with lengths \(L_\mu>0\), let \(V=\prod_{\mu=1}^4L_\mu\). Every flat-holonomy adjoint channel has momenta of the form \(p_\mu=2\pi n_\mu/L_\mu+v_\mu\). The vectors \(v\) are the allowed adjoint shifts of the commuting flat holonomies. The complete spectrum, including shifts at which zero modes appear, is retained.

For any \(r\geq0\),

\[
e^{-r^4/\Lambda_0^4}-e^{-r^4/\Lambda^4}
\leq(\Lambda^{-4}-\Lambda_0^{-4})r^4e^{-r^4/\Lambda_0^4}.
\]

Moreover, direct maximization gives

\[
\sup_{z\geq0}z^3e^{-z^4+z^2}
=
\left(\frac{1+\sqrt{13}}4\right)^{3/2}
\exp\!\left(\frac{\sqrt{13}-5}{8}\right).
\]

To check the constant, write \(u=z^2\); the logarithmic derivative vanishes at \(4u^2-2u-3=0\), whose positive root is \(u=(1+\sqrt{13})/4\).

For every real shift \(v\), the one-dimensional Gaussian sum obeys

\[
\sum_{n\in\mathbb Z}
\exp\!\left[-\frac{(2\pi n/L+v)^2}{\Lambda_0^2}\right]
\leq 1+\frac{L\Lambda_0}{2\sqrt\pi}.
\]

Indeed, Poisson summation expresses the shifted sum as a Fourier series with nonnegative coefficient magnitudes, whose maximum is at zero shift. At zero shift, comparison of the monotone Gaussian sum with its integral gives the displayed bound.

Combining these exact inequalities proves, uniformly in every commuting flat holonomy,

\[
\boxed{
\begin{aligned}
\gamma_{\mathrm{flat};\Lambda,\Lambda_0}^2
\leq{}&
\left(\frac{1+\sqrt{13}}4\right)^{3/2}
\exp\!\left(\frac{\sqrt{13}-5}{8}\right)\\
&\times
\frac{(\Lambda^{-4}-\Lambda_0^{-4})\Lambda_0^3}{V}
\prod_{\mu=1}^4
\left(1+\frac{L_\mu\Lambda_0}{2\sqrt\pi}\right).
\end{aligned}
}
\]

The estimate applies separately with the same constant to every shifted adjoint channel. Their direct sum therefore has this same bound for unit internal vectors: the squared component weights sum to one. This is an estimate on the intact spinor and adjoint fibers, not a component expansion of the action.

For the logarithmic scale derivative,

\[
\frac{\partial_t\chi(p)}{|p|}
=\frac{4|p|^3}{\Lambda^4}e^{-|p|^4/\Lambda^4}.
\]

The same maximum and Gaussian sum give

\[
\boxed{
\begin{aligned}
\gamma_{\partial_tJ,\mathrm{flat}}^2
\leq{}&
4\left(\frac{1+\sqrt{13}}4\right)^{3/2}
\exp\!\left(\frac{\sqrt{13}-5}{8}\right)\\
&\times
\frac1{\Lambda V}
\prod_{\mu=1}^4
\left(1+\frac{L_\mu\Lambda}{2\sqrt\pi}\right).
\end{aligned}
}
\]

The zero-momentum shell covariance is still zero by continuity, so kernel-rank changes cause no singularity in these shell bounds. A positive Gaussian majorant is used only to bound the magnitude; it is not a fermionic positivity claim.

This extension is limited to the canonical free gluino in commuting flat backgrounds. It does not control general gauge curvature, the unrestricted vector-superfield covariance, or the mixed ghost/auxiliary sectors.

### 17.8 What this does and does not settle

The previous fixed-radius mode-count obstruction is replaced by a proved radius-transfer theorem, with exact free-gluino constants and no finite-degree truncation. The full density and all its external odd-source coefficients can be transported if they belong to the input space at the larger radius. Together with an independently proved bosonic weighted Gaussian estimate, this gives a complete mixed integration bound for admissible input densities.

The normalization \(\mathcal G_J1=1\) is an algebraic convention for a Gaussian expectation. It is not a proof that the interacting physical partition function is nonzero. Gram factorization with two different vector families does not imply positivity. The earlier zero-density counterexample remains valid.

The missing physical steps include: the complete Euclidean gauge and contour prescription; all commuting ghost coordinates; a single common full covariance estimate; actual unbounded interacting density membership; locality and connected-volume bounds; a uniform ultraviolet trajectory; nonzero normalization in the chosen physical sector; and symmetry-compatible reconstruction.

No physical milestone score is increased by this scratch note.

## 18. Weighted unbounded densities and joint symmetry control

### 18.1 Weighted Gaussian integration on the complete coefficient space

Use the exterior generators and increasing subsets of Section 6. Let the bosonic space be a real separable Hilbert space. In the weighted norms below, \(a\geq0\) is a scalar weight; the index on \(Q_a\) retains its separate Weyl-spinor meaning. For a complete density \(F(x,\psi)=\sum_I F_I(x)\psi_I\), define

\[
\|F\|_{a,\rho}
=\sum_I\rho^{|I|}\sup_x e^{-a\|x\|^2}|F_I(x)|.
\]

Each weighted coefficient is required to be bounded and uniformly continuous. Complete the coefficient space in this norm. The sum of suprema is intentional; it is stronger than the supremum of the sum in Section 6, and no interchange of those operations is assumed. At \(a=0\) it contains bounded complete densities, without requiring them to be close to one.

Let \(\bar\Delta_{\mathrm{boson}}\) be a positive trace-class covariance on the Hilbert space. Denote convolution with its centered Gaussian probability measure by \(B_{\bar\Delta_{\mathrm{boson}}}\). Assume

\[
2a\|\bar\Delta_{\mathrm{boson}}\|<1,
\qquad
b=\frac{a}{1-2a\|\bar\Delta_{\mathrm{boson}}\|}.
\]

The exact Gaussian quadratic moment is

\[
\int e^{a\|x+y\|^2}\,d\mu_{\bar\Delta_{\mathrm{boson}}}(y)
=\det(1-2a\bar\Delta_{\mathrm{boson}})^{-1/2}
\exp\!\left[a\left\langle x,(1-2a\bar\Delta_{\mathrm{boson}})^{-1}x\right\rangle\right].
\]

Here the determinant is the convergent product over the eigenvalues of the trace-class covariance. Completing the square in each Gaussian direction proves the identity; the spectral expansion and monotone convergence prove it for the full Hilbert Gaussian. Zero eigenvalues give unit factors and leave the corresponding arguments fixed.

It follows coefficient by coefficient that

\[
\boxed{
\|B_{\bar\Delta_{\mathrm{boson}}}F\|_{b,\rho}
\leq
\det(1-2a\bar\Delta_{\mathrm{boson}})^{-1/2}\|F\|_{a,\rho}.
}
\]

For every eigenvalue \(\lambda\geq0\),

\[
-\frac12\log(1-2a\lambda)
\leq\frac{a\lambda}{1-2a\|\bar\Delta_{\mathrm{boson}}\|}.
\]

Summing gives the explicit bound

\[
\det(1-2a\bar\Delta_{\mathrm{boson}})^{-1/2}
\leq
\exp\!\left[
\frac{a\operatorname{Tr}\bar\Delta_{\mathrm{boson}}}
{1-2a\|\bar\Delta_{\mathrm{boson}}\|}
\right].
\]

Weighted uniform continuity is preserved. Indeed, put \(f(x)=e^{-a\|x\|^2}F_I(x)\). Completing the same square expresses the weighted output as the product of a bounded nonpositive-quadratic exponential and the convolution of \(f\) evaluated at \((1-2a\bar\Delta_{\mathrm{boson}})^{-1}x\), with Gaussian covariance \(\bar\Delta_{\mathrm{boson}}(1-2a\bar\Delta_{\mathrm{boson}})^{-1}\). Both factors are bounded and uniformly continuous. The coefficient sum is controlled by the displayed bound.

The constants are independent of the number of coordinates whenever the covariance norm and trace have uniform bounds. This is a conditional uniformity statement with explicit hypotheses. The scalar holonomy covariance constructed above satisfies them at each fixed cutoff and finite volume, uniformly in the holonomy coordinates. The estimates do not yet cover the complete gauge-fixed superspace covariance.

#### Products and derivatives require their own bounds

For two weights \(a_1,a_2\geq0\), multiplication gives exactly

\[
\|FG\|_{a_1+a_2,\rho}
\leq\|F\|_{a_1,\rho}\|G\|_{a_2,\rho}.
\]

Thus positive weights form a scale of spaces, not a Banach algebra at one fixed weight. In particular, membership of an unbounded action does not justify exponentiating its norm as though the weight were fixed.

For a fixed exterior generator and \(R\geq\rho>0\),

\[
\|\partial_{\psi_i}^{\,l}F\|_{a,\rho}
\leq R^{-1}\|F\|_{a,R}.
\]

For the sum over all source-coordinate derivatives, \(R>\rho\) gives

\[
\sum_i\|\partial_{\psi_i}^{\,l}F\|_{a,\rho}
\leq\frac{1}{R-\rho}\|F\|_{a,R}.
\]

The second estimate follows from

\[
n\rho^{n-1}(R-\rho)
\leq R^n-\rho^n\leq R^n.
\]

Bosonic differentiation is not bounded by a density norm alone. When the corresponding Fréchet derivative norms are included and satisfy the same weighted bounds, dominated Gaussian differentiation gives

\[
D_x^k B_{\bar\Delta_{\mathrm{boson}}}F
=B_{\bar\Delta_{\mathrm{boson}}}D_x^k F
\]

and the same determinant estimate for each derivative order. Here \(D_x^k\) denotes the full \(k\)-linear Fréchet derivative, without choosing physical spinor components. Establishing these derivative bounds for the actual symmetry generators remains a separate requirement.

### 18.2 Combined full-source integration

Suppose the odd covariance has the Gram bound \(\gamma\) proved in the preceding fermionic estimate. Bosonic and odd contractions commute. Their exact combined density map obeys

\[
\boxed{
\|B_{\bar\Delta_{\mathrm{boson}}}\,e^{\Delta_J}F\|_{b,\rho}
\leq
\det(1-2a\bar\Delta_{\mathrm{boson}})^{-1/2}
\|F\|_{a,\rho+\gamma}.
}
\]

There is no degree cutoff and no small-coupling series in this theorem. Exterior source coefficients with zero covariance are retained. The statement proves absolute coefficientwise existence and a bound for the complete output whenever the displayed input norm is finite. It does not identify that input with the physical gauge density.

#### A nonperturbative unbounded input with infinitely many possible source degrees

Take one real bosonic variable \(x\), \(g>0\), and an even quadratic exterior element

\[
H(\psi)=\sum_{i<j}h_{ij}\psi_i\psi_j,
\qquad \sum_{i<j}|h_{ij}|<\infty.
\]

This auxiliary model has complete initial density

\[
W_0(x,\psi)=e^{-gx^4}e^{-xH(\psi)}.
\]

For a fixed source radius \(R>0\), set \(B=R^2\sum_{i<j}|h_{ij}|\). Expansion in exterior degree, retaining every degree, gives

\[
\|W_0\|_{0,R}
\leq\sum_{n=0}^{\infty}\frac{B^n}{n!}
\sup_{r\geq0}r^n e^{-gr^4}.
\]

For every \(r\geq0\),

\[
\frac{(Br)^n}{n!}\leq2^{-n}e^{2Br},
\qquad
\sup_{r\geq0}(2Br-gr^4)
=\frac{3B^{4/3}}{2^{4/3}g^{1/3}}.
\]

The maximum occurs at \(r=(B/(2g))^{1/3}\). Therefore

\[
\boxed{
\|W_0\|_{0,R}
\leq2\exp\!\left[\frac{3B^{4/3}}{2^{4/3}g^{1/3}}\right]<\infty.
}
\]

Each coefficient is a polynomial times \(e^{-gx^4}\), hence bounded and uniformly continuous. The norm sum converges by this estimate. For every finite bosonic Gaussian variance and every odd shell with \(R\geq\rho+\gamma\), the entire density consequently has a well-defined integrated output with the same displayed bound. No smallness of \(g\) or of the Yukawa coefficients was used. A logarithm is not asserted across zeros of the resulting scalar coefficient.

This proves a positive existence result for an unbounded interaction with an untruncated, countable exterior source algebra. Its summability and quartic coercivity hypotheses have not been proved for supersymmetric Yang–Mills. In particular, gauge quartic terms do not control all gauge and commuting directions merely because this one-variable quartic does.

### 18.3 Complete physical-gluino interaction density membership

#### Scope

This proves a finite-volume norm estimate for the full exponential of the canonically normalized physical gluino gauge interaction. It retains all exterior degrees and spinor contractions. It does not supply a complete Euclidean superspace gauge measure, the commuting ghost contours, the pure gauge stability estimate, or an ultraviolet trajectory.

The coefficient space is the continuum total-variation kernel space. It is not silently identified with a countable point-label coefficient algebra.

#### 18.3.1 Canonical normalization and invariant fiber calculation

Use the compact real Lie algebra \(\mathfrak{su}(2)\) in its anti-Hermitian convention. Normalize its real invariant inner product by

\[
\langle A,B\rangle=-2\operatorname{Tr}_{\mathrm{fund}}(AB).
\]

The adjoint quadratic index is then two:

\[
\operatorname{Tr}_{\mathrm{adj}}
[(\operatorname{ad}A)^\dagger\operatorname{ad}B]
=2\langle A,B\rangle.
\]

For completeness, an anti-Hermitian traceless fundamental matrix with eigenvalues \(it,-it\) has \(|A|^2=4t^2\). Its adjoint eigenvalues are \(0,2it,-2it\), hence its adjoint Hilbert–Schmidt norm squared is \(8t^2=2|A|^2\). Unitary invariance and polarization give the displayed bilinear identity.

For the four-component complex Euclidean spinor space, keep the spinor maps intact and use

\[
(\gamma^\mu)^\dagger=\gamma^\mu,\qquad
\operatorname{Tr}_{\mathrm{spin}}
[(\gamma^\mu)^\dagger\gamma^\nu]=4\delta^{\mu\nu}.
\]

Let the charge-conjugation matrix obey

\[
\mathcal C^\dagger\mathcal C=1,\qquad
\mathcal C^T=-\mathcal C,\qquad
\mathcal C\gamma^\mu\mathcal C^{-1}=-(\gamma^\mu)^T.
\]

Consequently \(\mathcal C\gamma^\mu\) is symmetric. The adjoint Lie bracket is antisymmetric with respect to the invariant real inner product. Therefore the spinor-adjoint map

\[
M(A)=\mathcal C\gamma^\mu\otimes\operatorname{ad}A_\mu
\]

is antisymmetric on a twelve-dimensional complex odd fiber.

Here \(\lambda\) is the complete pair of independent Euclidean Weyl spinors, treated as a spinor section without imposing a Euclidean Majorana reality condition. The physical interaction, in this canonical convention, is

\[
I_{\mathrm{gluino}}(A,\lambda)
=\frac g2\int
\lambda^T M(A)\lambda\,dx.
\]

The Hermitian connection used in Section 16 and the present canonically normalized anti-Hermitian field obey \(iA_{\mu,\mathrm{Section\ 16}}=gA_{\mu,\mathrm{here}}\) when their adjoint covariant derivatives are identified. A phase coming from another compatible Euclidean convention does not change the absolute norm estimates. The numerical prefactor must nevertheless be matched explicitly before transporting this result to another superspace action normalization.

Write \(|A|^2=\sum_{\mu=1}^4\langle A_\mu,A_\mu\rangle\). The Hilbert–Schmidt norm, defined by \(\|M\|_{\mathrm{HS}}^2=\operatorname{Tr}(M^\dagger M)\), satisfies

\[
\begin{aligned}
\|M(A)\|_{\mathrm{HS}}^2
&=\sum_{\mu,\nu}
\operatorname{Tr}_{\mathrm{spin}}
[(\gamma^\mu)^\dagger\gamma^\nu]\,
\operatorname{Tr}_{\mathrm{adj}}
[(\operatorname{ad}A_\mu)^\dagger
\operatorname{ad}A_\nu]\\
&=8|A|^2.
\end{aligned}
\]

This uses trace identities on the complete spinor-adjoint map; the physical action is not expanded into components.

#### 18.3.2 Full continuum coefficient norm and the factor \(1/2\)

Let \(X\) be spacetime together with the odd internal labels. Write a complete source functional using antisymmetric finite complex measures:

\[
F(\lambda)=
\sum_{m=0}^\infty\frac1{m!}
\int_{X^m}\lambda(x_1)\cdots\lambda(x_m)\,
d\mu_m(x_1,\ldots,x_m).
\]

Its odd-source norm at radius \(\rho>0\) is

\[
\|F\|_\rho=
\sum_{m=0}^\infty\frac{\rho^m}{m!}
\|\mu_m\|_{\mathrm{TV}}.
\]

The subscript denotes total variation. The complete signed shuffle product gives
\(\|FG\|_\rho\leq\|F\|_\rho\|G\|_\rho\).

For the local bilinear, the coefficient measure is supported on coincident spacetime arguments and has matrix coefficient \(gM(A(x))\). In an orthonormal odd-fiber basis, the prefactor \(1/2=1/2!\) exactly cancels the two entries of each antisymmetric ordered pair. Hence its degree-two norm is

\[
\|I_{\mathrm{gluino}}(A)\|_\rho
=|g|\rho^2\int\sum_{i<j}|M(A(x))_{ij}|\,dx.
\]

The indices in this equality label coefficients of the auxiliary exterior norm, not a replacement of the physical spinor contraction.

There are \(12\cdot11/2=66\) independent antisymmetric pairs. Cauchy–Schwarz and antisymmetry give

\[
\sum_{i<j}|M_{ij}|
\leq
\sqrt{66}
\left(\sum_{i<j}|M_{ij}|^2\right)^{1/2}
=
\sqrt{\frac{66}{2}}\|M\|_{\mathrm{HS}}.
\]

Using the invariant identity above proves

\[
\boxed{
\|I_{\mathrm{gluino}}(A)\|_\rho
\leq
2\sqrt{66}\,|g|\rho^2\int|A(x)|\,dx.
}
\]

On a finite spacetime volume \(V\),

\[
\int|A(x)|\,dx\leq\sqrt V\,\|A\|_{L^2}.
\]

Define the explicit nonnegative constant

\[
B=2\sqrt{66}\,|g|\rho^2\sqrt V.
\]

Then \(\|I_{\mathrm{gluino}}(A)\|_\rho\leq B\|A\|_{L^2}\).

#### 18.3.3 Complete exponential and an explicit large-field weight

For \(a>0\), use the mixed norm

\[
\|F\|_{a,\rho}
=
\sum_{m=0}^\infty\frac{\rho^m}{m!}
\sup_A e^{-a\|A\|_{L^2}^2}
\|\mu_m(A)\|_{\mathrm{TV}}.
\]

This takes the supremum of each full exterior-degree kernel. A finer coefficient-by-coefficient norm may require a separate estimate.

The \(n\)-th term of the full exponential
\(\exp[-I_{\mathrm{gluino}}(A)]\) has exterior degree \(2n\). The multiplication bound gives its norm at most

\[
\frac{B^n}{n!}\|A\|_{L^2}^n.
\]

Thus

\[
\boxed{
\|\exp[-I_{\mathrm{gluino}}]\|_{a,\rho}
\leq
1+\sum_{n=1}^\infty
\frac{B^n}{n!}
\left(\frac{n}{2ae}\right)^{n/2}.
}
\]

The maximum of \(r^ne^{-ar^2}\), \(r\geq0\), occurs at
\(r=\sqrt{n/(2a)}\). No degree in this sum is discarded.

For any \(s>B\), positivity of the exponential series gives
\(r^n/n!\leq s^{-n}e^{sr}\). Since

\[
\sup_{r\geq0}e^{-ar^2+sr}=e^{s^2/(4a)},
\]

summing over \(n\) yields

\[
\|\exp[-I_{\mathrm{gluino}}]\|_{a,\rho}
\leq
\frac{e^{s^2/(4a)}}{1-B/s}.
\]

For \(B>0\), choose \(s=2B\). If \(B=0\), the density is one. Therefore the following bound holds for every real \(g\):

\[
\boxed{
\|\exp[-I_{\mathrm{gluino}}]\|_{a,\rho}
\leq
2\exp\!\left(\frac{264g^2\rho^4V}{a}\right).
}
\]

For \(0\leq B<\sqrt a\), choosing \(s=\sqrt a\) and summing only \(n\geq1\) also gives

\[
\boxed{
\|\exp[-I_{\mathrm{gluino}}]-1\|_{a,\rho}
\leq
e^{1/4}\frac{B}{\sqrt a-B}.
}
\]

This last inequality is smallness in a weighted norm. It does not imply pointwise smallness on all gauge fields, global invertibility, a nonzero partition function, or existence of a global logarithmic action.

#### 18.3.4 Exact one-region scaling check

For a region at scale \(\Lambda>0\), take positive dimensionless parameters \(v,\eta,\zeta\) and set

\[
V=v\Lambda^{-4},\qquad
\rho=\eta\Lambda^{3/2},\qquad
a=\zeta\Lambda^2.
\]

Then the complete exponent is exactly

\[
\boxed{
\frac{B^2}{a}
=
\frac{264g^2\eta^4v}{\zeta}.
}
\]

The explicit source radius and bosonic weight cancel the engineering powers of \(\Lambda\) on one region. This is not a proof of locality, a global cutoff-uniform constructive norm, accumulation control across regions/scales, or the physical continuum model.

The estimate may be combined with the fermionic radius theorem by using the larger input radius \(\rho+\gamma\). Any subsequent bosonic Gaussian integration also requires its own weighted-density domain and stability bounds.

#### Gauge-field derivatives and a common entire-source domain

For each finite \(R>0\), put \(B=2\sqrt{66}|g|R^2\sqrt V\) in this paragraph. The map \(A\mapsto I_{\mathrm{gluino}}(A)\) is bounded linear from the real gauge-field Hilbert space to the even continuum coefficient-measure algebra. For gauge variations \(h_1,\ldots,h_k\), even factors commute and exact differentiation gives

\[
D_A^k e^{-I_{\mathrm{gluino}}(A)}[h_1,\ldots,h_k]
=(-1)^k I_{\mathrm{gluino}}(h_1)\cdots I_{\mathrm{gluino}}(h_k)
e^{-I_{\mathrm{gluino}}(A)}.
\]

Take the operator norm over \(\|h_j\|_{L^2}\leq1\) in each coefficient degree and use the same weighted total-variation sum. Since each \(I_{\mathrm{gluino}}(h_j)\) is independent of \(A\), the preceding product estimate gives

\[
\boxed{
\|D_A^k e^{-I_{\mathrm{gluino}}}\|_{a,R;\mathrm{op}}
\leq2B^k e^{B^2/a},
\qquad k\geq0.
}
\]

Each weighted coefficient polynomial is bounded and uniformly continuous: its Fréchet derivative has a polynomial bound times a Gaussian, hence is bounded. The convergent degree sum supplies the required complete coefficient space. The weighted Gaussian theorem applies to these Banach-valued measure coefficients by the same integral triangle inequality.

Membership holds for every positive \(a\) and every finite source radius. Thus this factor lies in the common entire-source domain for arbitrary finite fermionic covariance compositions. A finite sequence of positive trace-class bosonic steps is also covered by choosing the initial weight strictly below the reciprocal of twice the sum of their covariance norms and using the weight budget below. These statements concern this interaction factor; Gaussian integration of the complete interacting density is not the product of separately integrated factors.

The derivative estimate controls ordinary gauge-background Fréchet derivatives of the gluino interaction factor. It does not control spacetime jets, the full supercharge action, or derivatives of the gauge and commuting-ghost factors.


### 18.4 Simultaneous Ward and master control at density level

Let \(T\) denote the combined even integration map, between the stated input and output weighted spaces. Its norm bound is the determinant factor above. Suppose \(Q_a\) and \(\bar Q_{\dot a}\) have compatible closed domains and, in the matched input/output conventions,

\[
Q_{a,\mathrm{out}}T=TQ_{a,\mathrm{in}},
\qquad
\bar Q_{\dot a,\mathrm{out}}T=T\bar Q_{\dot a,\mathrm{in}}.
\]

Then

\[
\|Q_{a,\mathrm{out}}TW\|_{b,\rho}
\leq
\det(1-2a\bar\Delta_{\mathrm{boson}})^{-1/2}
\|Q_{a,\mathrm{in}}W\|_{a,\rho+\gamma},
\]

and the identical estimate holds for the barred generator. With a nonzero intertwining error, add the output norm of \((Q_{a,\mathrm{out}}T-TQ_{a,\mathrm{in}})W\); no unexplained error bound is assumed.

For the quantum gauge identity, distinguish total and interaction densities. Section 5 uses \(W=e^{-S_I}\), while the master operator acts on \(e^{-S_0}W\). The required exact intertwining is therefore

\[
e^{S_{0,\mathrm{out}}}\Delta_{K_{\mathrm{out}}}
\bigl(e^{-S_{0,\mathrm{out}}}TW\bigr)
=T\!\left[
e^{S_{0,\mathrm{in}}}\Delta_{K_{\mathrm{in}}}
\bigl(e^{-S_{0,\mathrm{in}}}W\bigr)
\right].
\]

If that identity and the corresponding domains hold, applying the same norm estimate controls the quantum master density defect with exactly the same determinant and radius bounds. The cutoff, antifield-dependent field shift, and free density must all be the matched ones from Section 5. Replacing this conjugated operator by \(\Delta_K W\) would in general be wrong.

Adding the density norm and these Ward/master norms gives a common graph estimate. Exact zero defects are preserved without dividing by a scalar coefficient and without deleting saturated source sectors. Integration cycles, their boundary terms, and membership of all these insertions remain hypotheses for the physical application. Separate absolute bosonic and fermionic bounds do not yet exploit cancellations between members of a supersymmetry multiplet; an improvement from those cancellations requires a further joint estimate.

### 18.5 Exact remaining obstructions and budgets

#### A positive full action does not bound its interaction density sufficiently

For a real Gaussian reference of variance \(c>0\), take the stable full action zero. Dividing out the free quadratic action gives the interaction density

\[
W(x)=e^{x^2/(2c)}.
\]

Its convolution at zero is exactly

\[
\int_{\mathbb R}\frac{dx}{\sqrt{2\pi c}}
e^{-x^2/(2c)}W(x)
=\int_{\mathbb R}\frac{dx}{\sqrt{2\pi c}}=\infty.
\]

For a coercive full action \(\delta\|x\|^2/2\) in \(n\) real dimensions, with identity reference covariance and \(0<\delta<1\), the same calculation instead gives

\[
\int d\mu_1(x)e^{(1-\delta)\|x\|^2/2}
=\delta^{-n/2}.
\]

Thus stability of the full action does not itself give either the strict Gaussian weight margin or uniform normalization after changing to an interaction density. These are auxiliary counterexamples, not divergence proofs for the gauge theory. Constant commuting gauge potentials have vanishing derivative quadratic action as well as curvature; they do not themselves realize the first scalar cancellation example.

#### A fixed positive weight is not stable under even one shell

The exact one-dimensional identity

\[
B_c(e^{ax^2})
=(1-2ac)^{-1/2}e^{ax^2/(1-2ac)}
\]

holds when \(2ac<1\). The input has weighted norm one at \(a\), but the output has infinite norm at that same weight whenever \(a,c>0\). The change from \(a\) to \(b\) in the theorem is necessary. Bounded transport between weighted spaces is not a strict contraction on one fixed space.

For successive covariances, if \(c_j\) denotes their operator norms and the sufficient weights are chosen by

\[
a_{j+1}=\frac{a_j}{1-2a_jc_j},
\]

then

\[
\frac1{a_N}=\frac1{a_0}-2\sum_{j=0}^{N-1}c_j,
\qquad
\prod_{j=0}^{N-1}\det(1-2a_j\bar\Delta_{\mathrm{boson},j})^{-1/2}
\leq
\exp\!\left[a_N\sum_{j=0}^{N-1}
\operatorname{Tr}\bar\Delta_{\mathrm{boson},j}\right].
\]

The reciprocal-weight identity assumes \(a_0>0\) and positive denominators at every step. If \(a_0=0\), every weight remains zero and the bosonic factors are one. These give explicit sufficient budgets for repeated steps. Direct Gram control of a summed odd covariance can improve the radius budget, but does not automatically prove that each complete intermediate density belongs to the domain required by an arbitrary subsequent shell.

#### A raw global trace budget fails in the ultraviolet

Consider just one scalar block on a torus of side \(2\pi\). Let \(M\) be a positive integer and take a shell from \(4M\) to \(M\). On integer momenta with every coordinate in \(\{M,\ldots,2M-1\}\), there are \(M^4\) modes and

\[
4M^2\leq |p|^2\leq16M^2,
\qquad
e^{-\left(|p|^2/(4M)^2\right)^2}\geq e^{-1},
\qquad
e^{-\left(|p|^2/M^2\right)^2}\leq e^{-16}.
\]

Consequently,

\[
\boxed{
\operatorname{Tr}\bar\Delta_{M,4M}
\geq\frac{e^{-1}-e^{-16}}{16}\,M^2.
}
\]

The exact Gaussian weight factor is at least \(\exp(a\operatorname{Tr}\bar\Delta_{M,4M})\) whenever defined. This is an actual lower bound on the operator norm: the input \(F(x)=e^{a\|x\|^2}\) has weighted norm one, and its output at \(x=0\) equals the determinant factor. Thus the raw fixed positive global weight does not give a uniform ultraviolet operator bound. Local scale-dependent weights, controlled vacuum factors, or a stronger joint cancellation estimate must be supplied; no such estimate follows by relabeling the present norm.

#### Density stability does not imply a symmetry graph bound

For one real variable and one exterior generator, let the auxiliary odd derivation be \(Q=\psi\partial_x\). The positive densities

\[
W_n(x)=\exp[-(1-\cos(nx))]
\]

satisfy \(0<W_n\leq1\), and their full action with the unit Gaussian reference is at least \(x^2/2\). Nevertheless evaluation at \(x=\pi/(2n)\) gives

\[
\|QW_n\|_{a,\rho}
\geq\rho n\exp\!\left[-1-\frac{a\pi^2}{4n^2}\right],
\]

which is unbounded as \(n\) increases. The common Ward/master derivative domain is an independent estimate, even after density membership and ordinary stability have been proved.

## 19. Continuation status, separate review, and exact verification

The continuation starts from the merged initial note, commit `a4d470c9c68d30df6db51bd42ad8749dffe54de9`, under the user's instruction to work on the three next physical goals. Li Botao is the human operator. The authoring system remains ChatGPT, GPT-6 Astra Pro: `susy_functional_rg` derived the gauge/contour results, `constructive_frg_audit` derived the fermionic estimates, and the root agent derived and integrated the weighted density and joint-identity statements. `frg_milestone_review` provides the separate internal AI review and exact verifier.

### What is now proved, and the first missing implication

| Goal | Proved progress | Required next proof |
|---|---|---|
| Complete Euclidean prescription | Exact integer-shift gauge relabeling and its cutoff mismatch; a positive trace-class scalar covariant shell across all flat holonomies; failure of a specified local commuting-ghost contour and a phase-preserving polar contour for invertible blocks. | Assemble the full superspace covariance, all contours and Jacobians, residual sectors, and chart transitions into one interacting integral with both identities. |
| Norms for the unbounded interaction and all sources | Complete Pfaffian radius-transfer theorem; continuum finite-variation kernel version; explicit canonical free-gluino constants; weighted Gaussian theorem; a complete unbounded quartic/Yukawa density; complete physical-gluino bilinear density and gauge-field derivative bounds at all finite source radii. | Prove actual gauge-density, derivative/contact, and source membership in one local scale-dependent norm, including every commuting ghost sector and uniform volume/cutoff control. |
| One jointly controlled physical interval | Exact conditional density-level graph transport for rigid supersymmetry and the correctly conjugated quantum master operator; explicit weight/radius budgets and obstructions. | Prove the hypotheses for the same interacting physical measure, and prove every complete output is admitted into the next step. |

The score remains **3/100**. The new results advance subproblems in Tasks 02 and 06–09; they do not satisfy any additional complete physical-model criterion in Section 12.

The next bounded work package is now:

1. Fix one background-superfield convention and specify every free covariance and commuting contour, including the determinant phases and residual kernels. Prove or disprove simultaneous gauge and rigid-supersymmetry transport for that complete regulated integral. The scalar spectral construction is one verified building block.
2. Replace the global scalar weight by a local, scale-dependent norm with explicit vacuum normalization. Include the full derivative/contact hierarchy and prove membership of the actual interaction density and both symmetry insertions. The raw trace and graph counterexamples in Section 18 must be addressed.
3. Establish a nonzero interval whose output remains in that same physical domain. A direct summed-covariance bound, a finite test, or a formal master action does not by itself establish this closure.

### Separate continuation review

**Independent continuation review, 26 November 2026 — ChatGPT, GPT-6 Astra Pro, agent `frg_milestone_review`, operating for Li Botao.** I independently checked the weighted Gaussian estimate, full-source Gram/Pfaffian radius transfer, covariance-time bounds, explicit free-gluino and flat-holonomy constants, gauge-chart calculation, scalar spectral covariance, commuting-ghost contour obstruction and polar determinant phase, quartic/Yukawa density membership, and physical-gluino bilinear membership estimate. I accept these results at their explicitly stated auxiliary or physical-factor scopes. They provide new partial evidence for Tasks 02, 06, 07, and 09; none satisfies a complete additional physical milestone. The continuum-route score remains **3/100**. The new exact verifier was independently implemented by this review agent. This is an internal AI review, not external human refereeing or formal verification.

The reviewer subsequently checked the integrated note, the all-order gauge-background Fréchet derivative estimate, and the common finite-composition domain. The final amendments distinguish the based group from its residual constant quotient, fixed-background from changing-background composition, positive from zero weight budgets, and the continuum measure norm from the finer discrete coefficient norm. The integer-shift transformations are not asserted to be homotopically nontrivial. No blocking mathematical correction remained at this stated scope.

### Exact finite verification

The following verifier tests the new rational Gram/radius estimate, Gaussian square-completion identity, holonomy relabeling, polar-contour determinant phase, and quartic maximum calculation. It is separate from the original Wick-sign verifier in Section 14. Its finite checks are not substituted for the written analytic arguments or a physical construction.

Save the block as `verify_weighted_flow.py` and run `python3 -I -B verify_weighted_flow.py`.

<!-- BEGIN WEIGHTED VERIFIER -->
```python
#!/usr/bin/env python3
"""Focused exact checks for weighted Gaussian and full-source flow bounds.

Rational finite fixtures check signs, normalization, and algebraic constants.
They do not establish infinite-dimensional bounds or a physical gauge theory.
"""

from fractions import Fraction as Q
from itertools import combinations


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def multiply(a, b):
    return [[sum((x * y for x, y in zip(row, col)), Q(0))
             for col in zip(*b)] for row in a]


def add(a, b):
    return [[x + y for x, y in zip(row, other)]
            for row, other in zip(a, b)]


def scale(s, a):
    return [[s * x for x in row] for row in a]


def determinant(a):
    a, answer = [row[:] for row in a], Q(1)
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return Q(0)
        if pivot != j:
            a[j], a[pivot], answer = a[pivot], a[j], -answer
        value = a[j][j]
        answer *= value
        for i in range(j + 1, len(a)):
            factor = a[i][j] / value
            a[i] = [x - factor * y for x, y in zip(a[i], a[j])]
    return answer


def inverse(a):
    n = len(a)
    rows = [row[:] + unit for row, unit in zip(a, eye(n))]
    for j in range(n):
        pivot = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        value = rows[j][j]
        rows[j] = [x / value for x in rows[j]]
        for i in range(n):
            if i != j:
                value = rows[i][j]
                rows[i] = [x - value * y for x, y in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def pfaffian(indices, covariance):
    if not indices:
        return Q(1)
    return sum(((-1) ** (j + 1) * covariance[indices[0]][indices[j]] *
                pfaffian(indices[1:j] + indices[j + 1:], covariance)
                for j in range(1, len(indices))), Q(0))


def wick_word(mask, covariance):
    indices = tuple(i for i in range(len(covariance)) if mask & (1 << i))
    answer = {}
    for size in range(0, len(indices) + 1, 2):
        for positions in combinations(range(len(indices)), size):
            selected = tuple(indices[p] for p in positions)
            sign = (-1) ** sum(p - j for j, p in enumerate(positions))
            remaining = mask ^ sum(1 << i for i in selected)
            answer[remaining] = sign * pfaffian(selected, covariance)
    return answer


def polynomial_product(a, b):
    answer = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            answer[i + j] += x * y
    return answer


def main():
    # A rational orthogonal Householder matrix gives an exact unit Gram bound.
    v = [Q(i) for i in range(1, 7)]
    squared = sum((x * x for x in v), Q(0))
    frame = [[Q(i == j) - 2 * v[i] * v[j] / squared
              for j in range(6)] for i in range(6)]
    symplectic = [[Q(0) for _ in range(6)] for _ in range(6)]
    for i in range(0, 6, 2):
        symplectic[i][i + 1], symplectic[i + 1][i] = Q(1), Q(-1)
    assert multiply(transpose(frame), frame) == eye(6)
    second_frame = multiply(symplectic, frame)
    assert multiply(transpose(second_frame), second_frame) == eye(6)
    covariance = multiply(transpose(frame), second_frame)
    assert transpose(covariance) == scale(Q(-1), covariance)
    assert all(covariance[i][j] for i, j in combinations(range(6), 2))
    assert pfaffian(tuple(range(6)), covariance) == Q(-1)
    radius, gram = Q(1, 3), Q(1)
    for mask in range(64):
        degree = bin(mask).count("1")
        result = wick_word(mask, covariance)
        norm = sum((abs(value) * radius ** bin(word).count("1")
                    for word, value in result.items()), Q(0))
        assert norm <= (radius + gram) ** degree
        if degree % 2 == 0:
            indices = tuple(i for i in range(6) if mask & (1 << i))
            assert abs(pfaffian(indices, covariance)) <= gram ** degree
    print("Unit Gram factorization: dense antisymmetric fixture, Pfaffian -1")
    print("Complete radius inequality: 64/64 basis words, radius 1/3 -> input 4/3")

    # Matrix identities imply square completion for every x and y in this fixture.
    c = [[Q(1, 3), Q(1, 12)], [Q(1, 12), Q(1, 4)]]
    weight, identity = Q(1, 2), eye(2)
    margin = add(identity, scale(-2 * weight, c))
    assert c[0][0] > 0 and determinant(c) > 0
    assert margin[0][0] > 0 and determinant(margin) > 0
    precision = add(inverse(c), scale(-2 * weight, identity))
    tilted = inverse(precision)
    resolvent = inverse(margin)
    shift = scale(2 * weight, tilted)
    assert tilted == multiply(c, resolvent)
    assert multiply(precision, shift) == scale(2 * weight, identity)
    assert scale(weight, resolvent) == add(
        scale(weight, identity),
        scale(Q(1, 2), multiply(transpose(shift), multiply(precision, shift))))
    ratio = determinant(tilted) / determinant(c)
    assert ratio == 1 / determinant(margin)
    print("Gaussian square completion: exact matrix identity; squared prefactor "
          + str(ratio))

    # Angles are measured in units of 2*pi; no floating-point trigonometry.
    angles = [Q(1, 7), Q(2, 5), Q(-3, 11), Q(4, 9)]
    lengths = [Q(2), Q(3, 2), Q(5, 3), Q(7, 4)]
    modes, shifts = [-4, 5, 0, 7], [2, -1, 3, -2]
    for charge in (-1, 1):
        initial = [(n + 2 * charge * a) / length
                   for n, a, length in zip(modes, angles, lengths)]
        shifted = [(n - 2 * charge * m + 2 * charge * (a + m)) / length
                   for n, m, a, length in zip(modes, shifts, angles, lengths)]
        reflected = [(n + 2 * (-charge) * (-a)) / length
                     for n, a, length in zip(modes, angles, lengths)]
        assert initial == shifted == reflected
    print("Charged holonomy shift and Weyl relabeling: exact in both charge sectors")

    unitary = [[Q(3, 5), Q(4, 5)], [Q(4, 5), Q(-3, 5)]]
    magnitude = [[Q(2), Q(0)], [Q(0), Q(3)]]
    block = multiply(unitary, magnitude)
    assert multiply(transpose(unitary), unitary) == eye(2)
    assert determinant(unitary) == -1
    assert multiply(transpose(unitary), block) == magnitude
    assert multiply(transpose(block), block) == multiply(magnitude, magnitude)
    phase_normalization = determinant(transpose(unitary)) / determinant(magnitude)
    assert phase_normalization == 1 / determinant(block) == Q(-1, 6)
    print("Polar contour phase: det(U)=-1; complete normalization -1/6")

    coupling, maximizing_radius = Q(2, 5), Q(3, 2)
    source_size = 2 * coupling * maximizing_radius ** 3
    maximum = 2 * source_size * maximizing_radius - coupling * maximizing_radius ** 4
    assert 2 * source_size == 4 * coupling * maximizing_radius ** 3
    assert maximum == Q(243, 40)
    assert maximum ** 3 == 27 * source_size ** 4 / (16 * coupling)
    gap = scale(coupling, [polynomial_product(
        [maximizing_radius ** 2, -2 * maximizing_radius, Q(1)],
        [3 * maximizing_radius ** 2, 2 * maximizing_radius, Q(1)])])[0]
    assert gap == [maximum, -2 * source_size, Q(0), Q(0), coupling]
    print("Quartic stationary maximum: 243/40; exact nonnegative gap factorization")
    print("PASS: finite algebraic fixtures only; no infinite-dimensional or physical conclusion")


if __name__ == "__main__":
    main()
```
<!-- END WEIGHTED VERIFIER -->

Observed output, exit status zero:

```text
Unit Gram factorization: dense antisymmetric fixture, Pfaffian -1
Complete radius inequality: 64/64 basis words, radius 1/3 -> input 4/3
Gaussian square completion: exact matrix identity; squared prefactor 144/71
Charged holonomy shift and Weyl relabeling: exact in both charge sectors
Polar contour phase: det(U)=-1; complete normalization -1/6
Quartic stationary maximum: 243/40; exact nonnegative gap factorization
PASS: finite algebraic fixtures only; no infinite-dimensional or physical conclusion
```

### Added source map

| Source | Use in this continuation | Scope limit |
|---|---|---|
| [Kadoh–Ukita, 1812.02351v2](https://arxiv.org/pdf/1812.02351), Section 3.1 and Appendix B | Euclidean superspace, independent Weyl spinors, and Wick-rotation conventions | Their gradient flow is not Wilsonian integration; no convergent global ghost contour is imported |
| [van Baal, Nuclear Physics B 369 (1992) 259–275](https://doi.org/10.1016/0550-3213(92)90386-P) | Gauge-copy and torus-identification context | The precise spectral identities used here are derived in Section 16 |
| [Giuliani–Mastropietro–Rychkov, 2008.04361v4, Appendix D.1](https://arxiv.org/html/2008.04361v4#A4.SS1) | Gram determinant mechanism for fermionic expectations | Its separate model construction is not transferred to the gauge theory |
| [Salmhofer–Wieczerkowski, math-ph/9909002](https://arxiv.org/abs/math-ph/9909002) | Constructive fermionic bounds and the additional requirements for connected quantities | A moment bound alone is not a local or connected-volume bound |
| [Brydges–Slade, 1403.7244](https://arxiv.org/abs/1403.7244), Sections 3.6 and 6 | Normed boson–fermion integration and large-field regulators as constructive context | The explicit Gaussian and source-radius estimates above are proved here; no physical gauge-domain theorem is imported |
