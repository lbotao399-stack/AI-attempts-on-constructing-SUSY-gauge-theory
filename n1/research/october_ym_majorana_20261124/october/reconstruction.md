# The October pure Wilson construction and its SU(2) specialization

The `YangMills.su2Theory` theorem fixes a single regular Wilson family $C$ before the choice of volume sequence. For every strictly increasing sequence $p$ of volume indices there exist a strictly increasing $q$ and one hierarchy $T$ such that `T.Properties (p ∘ q)` holds. Its four clauses are convergence of the lattice law to the unselected hierarchy, Wightman reconstruction, an operator product expansion, and a centered-trace test that excludes the specified finite family of Wick profiles. The stronger submitted `constructed` theorem fixes any positive construction penalty before $C$. It supplies a refinement, a mixed table $S$, a final witness $F$ and the OPE/contact data for every requested extraction order. [Submitted statement](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/ChallengeSpec.lean#L164-L188) · [Construction](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/Construction.lean#L16-L42) · [SU(2) specialization](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/ConcreteSU2.lean)

**A3. The finite law and its evolution.** At cutoff $N$ and volume index $p$, let $U_\square$ be the ordered product around an elementary plaquette, $dH(U)$ product probability Haar measure, and $\beta=C.\mathrm{beta}\,N\,p$. In the two-dimensional defining representation the energy and law are

$$
E(U)=\sum_{\substack{\square\\\mathrm{unoriented\ plaquettes}}}
  \left(1-\tfrac12\operatorname{ReTr} U_\square\right),\qquad
d\mu_\beta(U)=\frac{e^{-\beta E(U)}dH(U)}{\int e^{-\beta E(V)}dH(V)},\qquad
\beta_{\rm lgt}=\frac{\beta}{2}.
$$

At level $m=N$ the history evaluates exactly to the bare weight $e^{-\beta E}$. At $m<N$ it applies `StepData.push` to the finer represented density. Its kernel integrates to one over the coarse Haar variables. Fubini gives equality of the two partition integrals at every step. `History.Transfer` controls the difference of consecutive inverse couplings after subtraction of `G.slopeConstant * log(block)`, with `G.slopeConstant = 11 * G.casimir / (24 π²)` in the source metric. This estimate and its uniform iteration are properties of the selected pure history. Coefficientwise linear transport of an integrable insertion alone supplies no analogous estimate for a changed fermion weight. [Bare law](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/PublicWilson.lean#L21-L40) · [Pure history and induction](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean#L213-L250) · [Coupling slope](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Colors.lean#L178-L185)

**A7. One continuum witness.** `Nonperturbative.existence` uses `fundedRun`, obtains `continuum_with_position_tests`, and retains the same $F$ when assembling reconstruction, separated and nested OPE, trace and contact results. `YangMills.constructed` transports these to the public hierarchy. `jointExistence` specializes the penalty to one and takes the full UV order with the requested volume sequence. In `combined_acceptance`, for every fixed simple group and positive penalty, one $C$ is chosen before all requests. For each requested order there is one refinement, one $S$, and one $F$ satisfying A1–A7. Convergence first uses the full mesh sequence at each physical volume containing the test support, then the refined volume sequence for that same smeared word. The limiting lattice value pairs the test against $S$. [Pure extraction](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Nonperturbative/Continuum.lean) · [Public endpoint proof](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/Solution.lean) · [Common witness](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/CombinedAcceptance.lean) · [Ordered limits](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/PublicWilson.lean#L84-L92)

**A1 and A2.** For separated words the integral of the phase expectation against the full-support phase probability equals the mixed table $S$. The independently defined Osterwalder–Schrader E0–E4 axioms and arity-linear growth bound E0′ apply to the selected centered stress-trace scalar on diagonal-flat Schwartz tests. Every registered gauge-invariant polynomial belongs to a finite degree, the local degree space agrees linearly with the invariant free on-shell quotient, and the same identification holds in every phase. Reconstructed field words span a dense subspace, and every nonzero quotient field acts nontrivially on at least one test. [Phase/OS and field predicates](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/AcceptanceSpec.lean)

**A6. Translation.** Let $B(x_0)$ be any registered quotient field, let the spectator word have distinct positions away from $x_0$, and take a smooth compact window $\chi$ equal to one near $x_0$ whose support misses the spectators. In every character phase $i$ the shell law and the field-derivative identification give

$$
-\int_{\mathbb R^4}d^4y\, (\partial_\mu\chi)(y)
 \big\langle T^{\mu}{}_{\nu}(y)B(x_0)\,\mathrm{spectators}\big\rangle_i
=\partial_{x_0^\nu}\big\langle B(x_0)\,\mathrm{spectators}\big\rangle_i .
$$

The Euclidean metric raises the first tensor component. Every shell integrand is integrable. Two allowed windows give the same derivative with coefficient one. [Explicit derivative and sign](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/docs/examples/TranslationWard-20261028.lean)

**A4 and A5.** Let $K_2$ denote the selected centered stress-trace two-point kernel. A traceless anti-Hermitian $2\times2$ matrix has an imaginary diagonal specified by one real number and an upper-right entry specified by two real numbers. Thus $\dim_{\mathbb R}\mathfrak{su}(2)=3$. Radial identification and the pure source's trace law give

$$
\lim_{x\to0,\ x\ne0}K_2(x)\,\|x\|^8\log^2(1/\|x\|)=\frac{3\cdot3}{\pi^4}=\frac9{\pi^4}.
$$

Positivity at a short separation in the selected phase, nonnegativity in all phases, continuity and full phase support imply strict positivity of the mixed value. A fixed separated smeared two-point observable consequently has an eighth-root magnitude tending to a positive value; it depends on its chosen test. The history has a common reference spacing and positive reference coupling across cutoffs and volumes. An intrinsic spectral mass does not follow from this test. [Trace coefficient](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/docs/examples/LeadingTrace-20261028.lean#L266-L305) · [Calibration and positive test](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/docs/examples/LatticeAndScale-20261028.lean)

**A8.** In a fixed hierarchy the OPE coefficient of channel $i$ of degree $j$ is chosen before spectators, phases and configurations. For cluster labels of total filtration degree $w$, cluster radius bounded by $Mr$, pairwise cluster distances at least $\eta r$, and spectator distances from the center and each other at least $c$, the bounds are $r^{j-w-\epsilon}$ on each coefficient and $r^{D+1-w-\epsilon}$ on the degree-$D$ truncation error. Here $M\ge0$ and $\eta,c,\epsilon>0$. Each sufficiently small radius threshold is chosen before the allowed locations and, for the remainder, before the phase. Subtraction of two phases doubles the remainder bound. The separate endpoint `OPE.constructed` proves A8 for a witness of the submitted properties. On the A7 witness itself, extract its hierarchy's `Properties.ope` from `Accepted.source` and apply `OPE.from_source` directly. [Explicit quantifiers](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/OPESpec.lean) · [OPE adapter](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/OPECheck.lean)

**Majorana comparison.** At zero external sources the Wilson–Majorana integrand multiplies the Wilson weight by $\operatorname{Pf}(CD_W(m))$. At degree two and higher the integrands contain other complementary Pfaffians and can survive where the vacuum Pfaffian vanishes. The pure history's `starts` field fixes its input to $e^{-\beta E}$, and its `steps` bound controls that input's local representation and coupling drift. Reuse for the Majorana theory requires a source-preserving comparison or new estimates for the entire joint gauge–fermion density through the scale iteration, including its partition normalization. The pure scalar OS theorem, stress tensor, and $9/\pi^4$ coefficient apply to the pure witness. [October finite moments](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/LatticeFamily.lean) · [Wilson–Majorana source block](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a25ea6491ecb34f4d2ba52b31e75d47cc308b63a/n1/research/stage30_20261124/wilson/exact_blocking.md)

The two coupling slopes can be compared in the same Wilson plaquette normalization. October's color metric is $-\operatorname{tr}_{\mathbf2}(XY)/2$, so the three anti-Hermitian Pauli matrices $-\mathrm i\sigma_j$ are orthonormal. For any one of these matrices the adjoint action has square $-4$ on each of the two other color directions and zero on its own. Hence `G.casimir` is $-3(-8)/3=8$ and October's pure slope for $\beta$ is $11\cdot8/(24\pi^2)=11/(3\pi^2)$. The SUSY repository uses $S_W=4E$, hence $\beta=4/g^2$ for this comparison. Its massless Wilson–Majorana one-loop result gives

$$
\left.\mu\frac{d(4/g_R^2)}{d\mu}\right|_{\mathrm{one\ loop}}
=-8g_R^{-3}\left(-\frac{6g_R^3}{(4\pi)^2}\right)=\frac3{\pi^2},\qquad
\frac{11}{3\pi^2}-\frac3{\pi^2}=\frac2{3\pi^2}.
$$

The [independent Lean specialization](su2_dimension_and_trace.md) kernel-checks the pure Casimir and coupling coefficient in the original source definitions. The last computation compares logarithmic coefficients. An all-scale bound on the Majorana remainder is a further requirement. [October color metric and Casimir](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Colors.lean) · [Compact Wilson–Majorana one-loop matching, equations (1)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a25ea6491ecb34f4d2ba52b31e75d47cc308b63a/n1/research/stage30_20261124/wilson/ward/compact_one_loop.md)

## Two stress insertions in the same phase

In any character phase of the same final table let $B(x_0)$ be the central quotient field and keep its finite list of exterior spectator fields fixed. Write $T_{ab}$ for the submitted Euclidean stress field and raise the gradient index with its Euclidean metric. Choose an outer window $\chi$ equal to one near $x_0$ and supported away from the spectators. An inner window $\psi$ can be chosen inside that plateau. In the following correlation brackets the exterior spectators and the phase are the same in every term:
$$
 \int d^4y\,d^4v\;
   \partial^a\chi(y)\,\partial^c\psi(v)
   \langle T_{ab}(y)T_{cd}(v)B(x_0)\cdots\rangle
   =\langle\partial_b\partial_d B(x_0)\cdots\rangle .
$$
For each nonzero outer test derivative, its tensor insertion is an exterior spectator for the inner window. The inner translation law gives $-\partial_d B$ and the outer translation law gives the second minus sign. Both gradient supports are compact, separated from one another and from the field positions. The kernel is smooth on their product. The two directional actions commute on this separated correlation by symmetry of its ordinary second derivative. This calculation applies to the Euclidean pure theory and uses the original stress normalization. It supplies no coincident stress contact or supercurrent algebra. [Lean proof](TranslationShells.lean) · [Five checked declarations](translation_shells_replay.json) · [Independent compilation of the official worked examples](examples_progress.json)

For a real skew Euclidean generator $g$, differentiate the submission's vector transformation law for the translation of a quotient field $B$. In its notation, for a coordinate axis $i$,
$$
  \mathrm{lie}(g)\,\partial_i B-\partial_i\big(\mathrm{lie}(g) B\big)
      =g^j{}_i\,\partial_j B .
$$
The matrix acts on the axis by the derivative at zero of the submitted one-parameter rotations. The other product-rule term differentiates the field in its original degree space. The angular stress shell about the central point, applied to $\partial_iB$ in any phase with exterior spectators, therefore inserts the sum of these two terms. [Lean derivation](EuclideanShellAlgebra.lean) · [Both axiom reports](euclidean_shell_algebra_replay.json)

With the inner window supported in the outer plateau, integrate first an inner translation and then an angular shell. Reversing their types instead gives an inner angular action followed by the outer translation. Subtract the two original double stress integrals. The normalized result in every phase is the sum of translation shells with the coordinate components of the rotated axis. This uses multilinearity of the central insertion with the same exterior spectator word on both sides. [Three checked nested angular and translation identities](NestedEuclideanShells.lean) · [Replay receipt](nested_euclidean_shells_replay.json)

For skew Euclidean rotations $g,h$ about the central point, two nested angular stress integrations in the same phase insert $\mathrm{lie}(g)\mathrm{lie}(h)B$. Reversing their order and subtracting inserts $\mathrm{lie}(gh-hg)B$. The inner Ward identity applies with the outer stress insertion among its spectators. For the last equality the differentiated rotation representation of the same final field space supplies the matrix commutator. This gives the rotation–rotation, rotation–translation and translation–translation brackets on separated phase correlations. [Angular and mixed shell calculations](NestedEuclideanShells.lean) · [Five kernel checks](nested_euclidean_shells_replay.json)

## Smearing an isolated OPE cluster

For $n+1$ Euclidean fields with one central field fixed, the other $n$ positions have $4n$ relative coordinates. Let $w$ be the sum of the field degrees in this cluster, $D$ its truncation degree and $\epsilon>0$ the loss in the submitted bound. With $p=4n+D+1-w-\epsilon>0$, the absolute radial integral of the remainder on every separated family of shapes obeys
$$
 \int_0^R r^{4n-1}|\mathrm{remainder}(r)|\,\mathrm dr
 \le \int_0^R r^{p-1}\,\mathrm dr=R^p/p .
$$
The admissible radius precedes the character phase, all spectator positions and the shape. These may vary with the radial coordinate when the weighted remainder is measurable. Integrating a bounded test over a set of allowed relative angles multiplies the bound by the test supremum and the angular measure. The angle set must retain the submitted pair-separation lower bound. This gives an ordinary integrable extension of this remainder through its isolated collision. Nested subcollisions and the lower-degree OPE terms require their own contact analysis. [Lean calculation](OPEClusterIntegral.lean) · [Kernel receipt](ope_cluster_integral_replay.json)

For the selected centered $SU(2)$ stress trace the invariant-mass-squared measure satisfies $M^{-6}\log^2 M\,\rho([0,M^2])\to1/(512\pi^5)$. Its twice-subtracted Euclidean two-point function has $s^{-2}(\log s)\Pi(s)\to3/(16\pi^2)$ in the indicated Fourier convention. [Derivation and choice of subtractions](trace_invariant_mass_and_subtractions.md) · [Independent review](trace_invariant_mass_and_subtractions_review.md)
