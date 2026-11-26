# A continuum Wilsonian route to four-dimensional supersymmetric Yang–Mills

## 1. Status, target, and provenance

**Target:** one interacting, untwisted, four-dimensional \(\mathcal N=1\), \(SU(2)\) quantum theory, with its complete physical correlation functions, positive spacetime reconstruction, supersymmetry currents, all four real supercharges, and a supersymmetric vacuum in a specified sector.

**Current result:** an exact smooth covariance prescription; a complete Gaussian–Grassmann integration theorem; a convergent fixed-point construction of its regulated density flow; explicit action and symmetry-defect estimates; and four precise obstructions to promoting these estimates directly to the physical theory. The actual nonperturbative supersymmetric gauge measure and its continuum limit are not constructed here.

- Date: 26 November 2026, Asia/Shanghai.
- Human operator: Li Botao (`lbotao399-stack`).
- Authoring system: ChatGPT, GPT-6 Astra Pro; root, `susy_functional_rg`, and `constructive_frg_audit` agents.
- Separate scope and finite-algebra reviewer: `frg_milestone_review`, ChatGPT, GPT-6 Astra Pro. These are internal AI reviews, not external human refereeing or formal verification.
- Input commit: `d7bd2c16ec772371aa3fbef24efab61c61e97b0a`.
- Task: [Issue 170](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/170).
- Independent route and file scope: `n1/research/functional_20261126/exact_wilsonian_flow.md`.
- Existing comparison gates: B08, C14, C15, and the continuum/current/supercharge gates in the [pinned lattice catalog](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d7bd2c16ec772371aa3fbef24efab61c61e97b0a/n1/milestones/catalog.md).

**Reviewed continuum ledger: 3/100; the separate review is recorded in Section 14.** The three points concern a generic supporting integration theorem. They are not a claim that three percent of the physical existence theorem is proved. The lattice scores are separate.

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

Version 1.0, initial scope. Full credit requires the whole acceptance statement and separate review. Partial evidence receives zero points. The weights measure proof obligations; they are not probabilities, completion times, or interchangeable lattice credits. Definitions, literature review, and passing code alone earn no construction points. Task 01 is deliberately labeled a generic supporting theorem.

| Task | Weight | Acceptance criterion | Depends on | Status |
|---|---:|---|---|---|
| 01. Exact covariance flow | 3 | Complete Gaussian–Berezin integration, signs, composition, and density evolution on the stated algebra; quantitative existence proof. | — | Proved here; separate review in Section 14 |
| 02. Actual regulated gauge model | 5 | One common full superspace action, gauge fixing, every ghost/auxiliary field, sources, contours, zero modes, boundary prescription, and normalization convention. | 01 | Open |
| 03. Finite-cutoff existence | 5 | Convergence and a valid physical normalization of that model, retaining vanishing-density and saturated sectors correctly. | 02 | Open |
| 04. Rigid supersymmetry | 4 | Exact identity for that same integral, including domain, Jacobian, regulator, all sources, and contacts. | 02, 03 | Open; generic transport proved |
| 05. Quantum gauge identity | 5 | Regulated master equation for that same model, with its global domain and anomaly conditions verified. | 02, 03 | Open; conditional transport proved |
| 06. Full interaction/source norms | 5 | Norms containing the actual unbounded interaction and complete source hierarchy, with proved multiplication, differentiation, and integration bounds. | 01, 02 | Open; simple norm obstruction proved |
| 07. Scale and locality bounds | 4 | Bounds for all covariance sectors, scale derivatives, spatial decay, and source operations, tracking cutoff and volume. | 02, 06 | Open |
| 08. Uniform local flow theorem | 6 | Exact nonlinear trajectory on a nonzero interval with existence/uniqueness estimates uniform in ultraviolet cutoff and volume in the required regime. | 03, 06, 07 | Open; auxiliary fixed point only |
| 09. Joint symmetry/flow estimates | 5 | Both full symmetry identities, allowed defects, and contacts propagated in the same physical norm and domain. | 04, 05, 08 | Open; explicit auxiliary estimate |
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

Future sessions should read this file and live Issue 170, inspect current `main`, and continue at the first unresolved estimate in Section 13. Preserve the exact counterexamples. Reassess the score only against the full criteria in Section 12, with a distinct scope review. A publication or merge does not itself establish an existence theorem.
