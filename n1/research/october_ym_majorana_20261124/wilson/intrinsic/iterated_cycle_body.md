# The original repeated compact block: scalar positivity and cycle bounds at every depth

Wilson–Majorana C13, normalized side-three steps, with the full intermediate gauge and fermion integrations. Human operator Li Botao. Research author OpenAI Codex. At step \(l\) use the given normalized 81-path gauge kernel and original forest coisometry \(Q_l\) on the gauge field of step \(l-1\). Its norm is one. The fermion kernel has mean \(3^{-1/2}Q_l\lambda_{l-1}\), precision \(3\), and normalization \(3^{-6V_l}\) at volume \(V_l\). Keep the stated antiperiodic temporal spin structure. [Exact repeated block](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage35_followup_20261124/gauge/averaged_compact_block.md#2-every-physical-coefficient-and-the-repeated-majorana-contact)

## Complete history and normalized body

At fixed gauge history write \(Q_{(j)}=Q_j\cdots Q_1\). The exact repeated contact is \(c_j C^{-1}\), where \(c_j=(1-3^{-j})/2\). Completing the normalized kernels, *before any original fermion integration*, gives density

$$
c_j^{6V_j}\exp\!\left[-\frac{1}{2c_j}
(\chi_j-3^{-j/2}Q_{(j)}\lambda_0)^TC
(\chi_j-3^{-j/2}Q_{(j)}\lambda_0)\right].
$$

Its final Berezin integral is one. Multiplication by the original source exponential before integration leaves all ordered coefficients and their contacts. At zero final field and zero original sources its integrated body at fixed gauge history, apart from its physical fine gauge weight and all intervening normalized gauge kernels, is

$$
c_j^{6V_j}\frac{\operatorname{Pf}\left(C\left[
D_W(m)+\frac{2}{3^j-1}Q_{(j)}^\dagger Q_{(j)}\right]\right)}
{\operatorname{Pf}(C)}.                                            \tag{1}
$$

Consequently the compressed finest matrix has Hermitian real part at least \(mI\) for \(m>0\). For clarity, the precision before eliminating the intermediate spinors also has a depth-uniform lower bound. Let \(x_0,\ldots,x_{j-1}\) be test vectors at the corresponding levels and set \(x_j=0\). The Hermitian real part of its quadratic form is at least

$$
m\|x_0\|^2+3\sum_{l=1}^j\|x_l-Q_lx_{l-1}/\sqrt3\|^2
\ \ge\ \min(m,3)(1-1/\sqrt3)^2\sum_{l=0}^{j-1}\|x_l\|^2.       \tag{2}
$$

Indeed the weighted downwards shift on the orthogonal direct sum of the first \(j\) spaces has norm at most \(1/\sqrt3\), so the vector of successive differences beginning with \(x_0\) has norm at least \((1-1/\sqrt3)\|(x_0,\ldots,x_{j-1})\|\). The last constraint at level \(j\) adds a nonnegative term.

Keep the original adjoint Majorana orientation. The matrix in (1) has the charge transpose and gamma-five Hermiticity of the input, a real normalized Pfaffian and positive determinant for \(m>0\). The sign continues from large positive mass because the accretive matrix remains nonsingular for every compact history. It follows that (1) is positive for every such history. At zero mass its finite polynomial limit is nonnegative. The trivial fine and intermediate background has strictly positive body: the antiperiodic time shift permits no fine covariantly constant vector there, so the Hermitian part of \(D_W(0)\) is strictly positive on this finite torus. By continuity there is an open neighborhood of positive body, and all the physical gauge kernels and the fine compact gauge weight are positive on it. The integrated scalar partition is therefore positive at \(m=0\) for every finite depth and compatible finite volume. This argument makes no uniform lower-bound claim about its magnitude.

## Intrinsic output cycle at each depth

Integrate in all final coarse links outside a prescribed simple cycle \(C\), leaving every intermediate gauge integral. The current kernel integrates to one on each omitted edge. Formula (1), multiplied by the physical Wilson weight and all intermediate normalized kernels, divided by its *actual* full integral, is a nonnegative probability on complete gauge histories for \(m\ge0\). The final 81-path mean and its Haar normalizer may depend on that whole history through the immediately preceding links. The proof of [the cycle estimate](compact_cycle_gluing.md) is pointwise in those means before the covariant fine-law average. The gauge invariance used there holds for the whole history: lift each final vertex transformation to its roots in every preceding gauge lattice and change variables in every original Haar integral. The coisometries and normalized kernels transform with their proper endpoint actions.

Thus equations (2)–(3) of the cycle estimate and its common positive analytic radius hold at *every* depth with the same constants for the same final parameter \(t=4\kappa/g^2\). They apply to the actual iterated scalar marginal and individually gauge-invariant integrable insertions, whose estimate contains their history \(L^1\) norm. The original full Grassmann hierarchy is retained by the iterated identity, although no joint norm for arbitrary open marks is asserted. Changing \(t\) with scale uses the stated constants at its actual final value. The rate from Haar minorization tends to zero when \(t\to\infty\); this does not propagate the first-block weak-coupling soft-mark estimates.

## A massless singular history at depth two

Choose a finite thermal torus compatible with two side-three blocks, trivial spatial links, and fundamental temporal holonomy giving an adjoint half-turn about \((1,1,1)\). Put its representative on the physical temporal seam. The combined antiperiodic spin and adjoint action is the identity on the two-dimensional real color plane \(v_1+v_2+v_3=0\). Constant spinors with these colors belong to the kernel of \(D_W(0)\). Inside the first cells the forest transport is trivial in this seam gauge, and \(Q_1\) maps each such site-constant vector to nine times that vector at every coarse site.

Choose an intermediate *pure gauge* connection independently, as allowed by the everywhere positive first gauge kernel. In every second-step 81-site cell let the root-to-site rotations be the identity on 27 sites (including the root), the cyclic permutation of the three color axes on 27 sites and its square on 27 sites. They are proper rotations with SU(2) lifts and are realized simultaneously by a pure gauge assignment at the distinct vertices. No second-cell forest crosses the thermal seam in this representative. The three rotations sum to the all-ones matrix, which annihilates the transverse color plane. Hence \(Q_2Q_1v=0\) there, while \(D_W(0)v=0\). The finest matrix in (1) is singular on at least eight spin-color coordinates at this history. It remains singular at deeper levels if that initial history is kept. For negative mass its real part on this subspace equals \(mI\). The first-block pointwise signed-mass gap therefore cannot be iterated unchanged; nonnegative history weights at zero mass suffice for the scalar cycle estimate above.

No exponential connected estimate for the complete interacting higher-degree action follows from (1)–(2). The argument supplies an actual later-depth marginal and identifies an explicit failure of pointwise uniformity at the mass endpoint.

## What Haar localization costs at weak coupling

At any fixed compatible finite volume and fixed finite depth \(j\), fix \(m>0\) and a contractible simple cycle \(C\) at the output. Send the original Wilson inverse gauge coupling to infinity and every gauge-kernel concentration parameter \(t_l=4\kappa_l/g_l^2\) to infinity. In the actual output scalar law normalized by its empty-link marginal,

$$
\mathbb E\!\left[\tfrac12\operatorname{tr}_{\bf2} V_C\right]\longrightarrow1.   \tag{3}
$$

First strip off (1), so the history is sampled from the normalized Wilson gauge law followed by the prescribed positive normalized gauge transition kernels. At fixed mass, depth and finite volume the omitted factor is continuous and strictly positive on the compact history space; its maximum divided by its minimum is finite and independent of the gauge couplings. Any event of probability tending to zero still has vanishing probability after the exact tilt and renormalization.

The finite-volume Wilson action is nonnegative and vanishes precisely on the flat configurations. On the compact complement of a neighborhood of that set its minimum is positive. A smaller open neighborhood of a minimum has positive Haar measure and action below half that minimum. Their integral ratio proves concentration near the flat set, with no uniqueness assumption on torons. On any flat configuration all 81 root-to-root paths for one coarse edge have identical transport: each path differs from the straight edge by boundaries of elementary squares on the covering lattice, and every path has the same covering endpoints. The coarse path configuration is itself flat. On a neighborhood of this compact set the arithmetic path mean has the form \(aW\), \(W\in SU(2)\), \(a\ge1/2\), by quaternionic polar decomposition, and \(W\) is continuous there. The conditional kernel at that edge has density proportional to \(\exp[t_l a\,\operatorname{tr}(V^{-1}W)/2]\). Outside a fixed chord ball of radius \(d>0\) about \(W\) its exponent is at most \(t_l a(1-d^2/2)\); a ball of radius \(d/2\) supplies the denominator lower bound \(t_l a(1-d^2/8)\) in the exponent times its positive Haar volume. These bounds are uniform in the preceding near-flat field. Compactness, continuity of the mean near the flat set and a union bound over the finitely many edges prove that the next gauge lattice concentrates near its flat set. Iterate for the fixed number of steps. A contractible output loop has unit holonomy on the whole flat set. Its bounded continuous normalized character then gives (3); the bounded positive history tilt restores the full scalar law.

Let \(h_C=\log(Z_C/Z_\varnothing)\) be the simple-cycle atom from (2) of the cycle note. Under product Haar on its edges the cycle holonomy is Haar and its fundamental character has zero mean. Consequently

$$
\left|\mathbb E\!\left[\tfrac12\operatorname{tr}_{\bf2}V_C\right]\right|
\le e^{\|h_C\|_\infty}-1.
$$

Uniform upper bounds \(\|h_C\|_\infty\le A e^{-b|C|}\) with fixed finite \(A\), \(b>0\) therefore fail for these canonical marginals across weak couplings and volumes: choose an arbitrarily long contractible rectangle, then take the weak-coupling limit on that fixed lattice. In fact even on a fixed cycle no all-background, coupling-independent supremum bound can hold. For any prescribed \(A\) choose a chord ball about identity with Haar probability below \(e^{-A}/2\); its probability under the true cycle law tends to one, whereas a density bounded above by \(e^A\) would give probability below one half. This is about the complete unmarked scalar and all compact chart centers. A reference subtraction, the relative soft-mark difference or a narrower real domain can have different bounds. Fourier/Haar localization that uses only this bare Haar marginal cannot obtain the full weak-coupling conclusion from positivity.

## Finite moving soft insertions at every depth

At the final step insert the exact factors \(1+z_x w_x^{\rm bad}\) of the first-block soft-mark construction on a prescribed nonempty finite set \(X\) of cells. Denote the resulting simple-cycle and empty-link scalar marginals by \(Z_C(z)\) and \(Z_\varnothing(z)\). Both still contain every fine and intermediate gauge integral and the actual original body (1). The final chord weights depend on the preceding fine configuration and the four outgoing final coarse links of their respective cells; their forest-frame chords are invariant under the induced gauge transformations. Let \(k=|X|\) and let \(d\) be the number of edges of \(C\) appearing in those final coarse arguments; \(d\le4k\). Write \(n=|C|-d\), and suppose \(n\ge1\).

Use the Taylor radius \(s\) no greater than the cycle estimate's radius and than half the outer radius of the [analytic chord estimate, equations (10)–(14)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage40_locality_20261124/background/analytic_soft_partition.md). For this use take its integer threshold parameter and radius satisfying (10). Only its global pointwise bound is needed: the moving weight has complete coefficient norm at most \(W=2^{12}(1+e)\) for *every* real compact gauge center. Indeed at real centers the chord sum is nonnegative, its complex perturbation obeys (13), and the elementary bound (4) on its exponential gives \(W\) by twelve Cauchy sums. The previous-scale first-block moment assumption is unnecessary here. Give every \(z_x\) a radius \(T>0\). With \(c=e^{-2t}\) as before, one obtains

$$
\left\|\frac{Z_C(z)-Z_\varnothing(z)}{Z_\varnothing(0)}\right\|_{s,T}
\le (1+TW)^k\left[(1-c)^n+
(e^{2t}+c/2)^{d+1}(1-c/2)^{n-1}\right].                       \tag{4}
$$

To prove this, split each of the \(n\) unmarked final kernels into the constant Haar factor \(c\) and its nonnegative remainder \(D_e=K_e-c\). In a term using the Haar part on even one such edge, that link is uniform and independent of the other integration variables, including all soft marks, when all cycle links are integrated. The product holonomy around \(C\) is then Haar given those remaining variables. The whole term remains invariant under the cycle vertex gauges after the fine-history integral. Gauge fixing a spanning path shows its cycle density is a class function of the holonomy; its Haar holonomy distribution is consequently equivalent to the marginal density being constant, coefficientwise in the marks. This constant equals its empty-link marginal. The identity for complex coarse probes follows by analytic continuation. Thus only the term selecting all \(n\) remainders contributes to the difference in (4).

In the empty marginal for that term, the unmarked edges integrate to \((1-c)^n\), and the other positive Haar kernels integrate to one after the marks are majorized. For the cycle marginal insert the vertex-gauge average used in the unmarked proof. First bound all marks in coefficient norm by \((1+TW)^k\). The omitted outside gauge kernels still integrate to one. Bound the \(d\) selected marked cycle edges' kernels and one unmarked cycle remainder by \(e^{2t}+c/2\) each. The remaining \(n-1\) unmarked edges are a forest; leaf integration of their norm costs at most \(1-c/2\) per edge. Divide by the actual positive history normalization. This proves (4) for every finite depth and \(m\ge0\).

If \((1+T)^k\le3/2\), the real bound \(0\le w_x^{\rm bad}\le1\) gives \(\|Z_\varnothing(z)/Z_\varnothing(0)-1\|_T\le1/2\). The inverse of this exact marked normalization has norm at most two after division by the unmarked baseline. Hence \(\|Z_C(z)/Z_\varnothing(z)-1\|_{s,T}\) is at most twice (4). Once that bound is below one half, the unique logarithm near one has norm at most four times (4), including repeated mark powers. This yields an intrinsic joint Taylor series, common across charts, for every sufficiently long cycle and any fixed finite marked set. It establishes no bound uniform in an extensive marked set or as \(t\) tends to infinity.
