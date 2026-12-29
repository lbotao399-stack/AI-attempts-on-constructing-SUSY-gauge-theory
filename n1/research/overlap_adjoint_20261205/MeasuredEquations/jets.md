# A separate local subtraction for each resolved measured contact

Use [equations §§1–5](equations.md), with all of its fixed data, physical gaps, left derivatives and limiting order. In particular the measured rows are at the fine links. A Borel multiplier is one jointly tested observation. It may use all prescribed measured gauge products and any permitted spectator history. All other measured link coefficients below are smooth transports or sums of transports and contractions such as the shared birth entries, with polynomial absolute costs after a fixed number of link derivatives. For the path lists of [Count §1](../overlap_local_ward_count_dec28.md) this last condition follows by differentiating a product of length $L$ at most $q$ times. There are at most $L^q$ assignments, each of bounded norm for fixed $q$, and the fine lengths are polynomial in $M$. No differentiability of a counting-square source **as a function of its site** is used.

**Problem.** Equation (10) controls a signed sum for each set $J$ of equations, and (11) controls each partial completion. Neither says that an individual hit has a finite bare limit. We give a simultaneous subtraction by distributions on the original measured incidence sets. The subtraction order may be larger than the power-counting order of a physical field product. It is chosen at fixed list. We do not identify it with any previously frozen individual subtraction.

## 1. Resolution before the estimate

For nonempty $J$ expand (7) in the displayed order. Normal order the creations and left deletions **inside** each graded commutator first, using $\partial_i X_j+X_j\partial_i=\delta_{ij}$. In particular delete the term with no contraction between the two factors of a graded commutator of multiplication and deletion operators: it cancels against the reverse product. For the link vector field apply the coefficient product rule. Expand $\Delta$ by (5), (6) and sum over the individual placements, sites and transport occurrences, recording their labels. Finally apply the remaining operator to the indicated physical word of (9), use (2), and extract the required coefficient. Call a term of this ordered expansion a record. One may sum any designated collection of the records.

A derivative of the joint Borel multiplier always means a fine-link derivative of its **whole** pullback, with the other coefficients smooth in the varied links. Keep as its incidence the bond at which the derivative acts. It is zero if the bond is absent from the entire measured array. Do not decompose this derivative into transverse coordinate derivatives of an arbitrary Borel function on the image. In contrast the smooth paths in the row matrices admit a mark for every individual occurrence. For observed smooth functions one can use finer designations with their corresponding derivative norms.

Write $U_{\rho,N}(\Phi)$ for a record with all signs and normalization, including the sign in (9), on the smooth physical test $\Phi$. Scalar coefficient extractions from the Borel test are viewed as measures. The label $\rho$ can include the actual fine coordinates. Before moving a weak derivative keep the chosen incidences fixed.

**Bound on a single resolution.** There is a fixed finite $B$ such that
$$
 \sum_\rho\|U_{\rho,N}(\Phi_\rho)\|_{\rm TV}
        \le C M^B \sup_\rho\|\Phi_\rho\|_{C^k} .                     \tag{1}
$$
One can also use bounded record-dependent numerical weights in the microscopic sums. Here $k$ accounts for the physical test derivatives. Expand finite differences by their values at shifted sites with powers of $a^{-1}$ included in $M^B$. For the bound one need only use the supremum of the *values* of the already differentiated test factors at the required points. The supports must obey the fixed physical gaps.

To see this, use (4) with an arbitrary smooth coefficient multiplying the undifferentiated word: for a single scalar $Y$ on the measured graph, pulled back to the fine links, one has
$$
       \gamma\,\omega\big((\mathcal X_eY)\,H\big)
                  =-\omega\big(Y L_e H\big).
$$
Here $H$ includes **all** other factors of the record after application of (2). Move every derivative on the hard multiplier this way, keeping the order. Each one is at a different varied root, and no such root retains a force from its own $L_e$ in (7). Existing forces at other roots are disjoint. The new terms have at most one force per root, ordinary marked kernels, the fixed exterior degrees and differentiated smooth factors. The cost of $\gamma^{-1}$ is polynomial on the trajectory. The same statements hold with the permitted spectator history by conditional reduction in equations §5. Thus its absolute-cost argument applies to the sum of these absolute bounds. It does not divide by a pointwise Pfaffian, or require a conditional density trace on a repair boundary. This proves (1) and gives the individual weak measures by the same fixed-cutoff argument. The estimate does not require cancellation of different records. Only the internal commutator cancellations **before** resolving are used.

## 2. Where the record is supported

Set $b_N^*=\lceil y^2\rceil$ and use a lattice distance including all periodic images. In the following argument a large fixed multiple of $b_N^*$ may be used in the incidence test. Discard a record for the purpose of the subtraction if an entry of a marked kernel has two of its ends or marks farther than $C_0 b_N^*$ apart. The discarded records themselves stay in the error. Their summed variation is $O_h(M^{-h})$ for every $h$: the truncation argument of equations §5 with $k'=\lfloor b_N^*/10\rfloor$ gives an $e^{-c y^2}$ tail in the indicated entry. Differentiating it when moving a weak derivative only adds marks, preserving that tail. Distance indicators use fixed coordinates, independent of the links. All factors left cost a power by (1). The same proof covers a fixed bounded number of intermediate indices by using the actual entries before summation.

For every remaining record each root $i\in J$ has a measured incidence within $C_1 b_N^*$ lattice bonds of its physical position. Here are the possibilities.

* In (5) choose the ordinary endpoint or the equation endpoint. In (6) a dotted coefficient has the differentiated bond, including a bond of the joint measured product for a weak derivative. A factor $b^T f$ has the endpoint of $f$. The term $f^TBf$ has two such endpoints, both close to the varied bond. The same rules apply before contracting the linear or deletion factor with a physical letter.
* In the recursion keep two possible locations for a free creation or deletion. It is connected by boundedly many short kernel entries either to an earlier varied root or to an actual measured column endpoint. In particular $\dot r^T X$ and $(C^{-1}\dot f)^T\partial$ in (6) can leave a letter at an endpoint **far from the differentiated bond**. Their current incidence is the bond. Their free index is at the endpoint. This also applies to the $\dot r$ part of $v$. The $b^Tf$ terms have the additional short marked kernel, so both descriptions apply there.
* A new link derivative differentiates a measured coefficient, giving its own incident bond, or marks an already rooted kernel. The latter would join separated roots and is absent on the short records. A contraction across a new commutator must meet one of the two kinds of free index above. In the first case it would join two roots. In the second it supplies a measured **endpoint** incident to the new root, even though the older bond can be far away. Any index left by the new primitive is short-connected to this new root. In the product term of (7) taking a contraction can remove free indices but cannot move any surviving index. Keep the recorded incidences even after the corresponding indices have been used. This proves the two-location assertion inductively. An additional derivative of the same long transport gives another bond of its own. No fine derivative passes out to the physical argument of $D_J$ as a link derivative.
* A smooth placement differentiated twice can therefore furnish two distinct incidences, at two different roots, with both derivative orders prescribed by (7). A critical distinction is that an exterior deletion on $P_i$ need not provide a measured site: the source factor in its **coefficient** already does so.

This proves the assertion by induction, with a constant depending only on the fixed number of operations and stencil radii. Choose one incident point $z_i$ at each such root. Use the midpoint for a bond, and use equal weights over tied choices if necessary to preserve the signed coordinate symmetries. For the remaining records,
$$
                  |x_i-z_i|\le C_2 a b_N^* ,
$$
where $x_i$ includes any bounded microscopic shift at which the profile is read. No profile on an elementary row is translated by this construction.

## 3. Local jets and the comparison

Apply the following operation only to physical test evaluations. For each $i\in J$ replace the already differentiated test as a function of $x_i$ by
$$
      P_i^{(m)}\Phi(x)=
       \sum_{|\alpha|\le m}\frac{(x_i-z_i)^\alpha}{\alpha!}
           \partial_{x_i}^{\alpha}\Phi(x_1,\ldots,z_i,\ldots) .       \tag{2}
$$
Use the unique short lifts for large $N$ and include their spin transitions. In (2) $\Phi$ denotes the test after any prescribed derivatives. For a finite difference take the same linear combination of the shifted evaluations. The $z_i$ are fixed during differentiation. Restrict the evaluations to the short records of §2. Define $J_{\rho,N}^{(m)}$ by this product of replacements on $U_{\rho,N}$ and by zero on discarded records. Each such term is a distribution of finite order carried by the **measured incidences** in these physical arguments. On an enlarged list of positions one carries along the other physical tests unchanged. At sufficiently fine spacing, taking a point in the support of a jet only requires the original gaps reduced by at most $O(a b_N^*)$ per argument. Equivalently impose half the fixed gaps in the sums before both evaluations, which leaves the original term and all nonzero short jet evaluations unchanged for large $N$.

For each fixed $m$ Taylor's integral remainder, applied successively to the variables and telescoping $1-\prod P_i^{(m)}$, gives
$$
 \sum_{\rho}\|(U_{\rho,N}-J_{\rho,N}^{(m)})(\Phi)\|_{\rm TV}
 \le C_m M^B (a b_N^*)^{m+1}\|\Phi\|_{C^{k+(m+1)|J|}}
             + C_h M^{-h}\|\Phi\|_{C^k}.                            \tag{3}
$$
Indeed the other Taylor factors cost bounded powers of $1+a b_N^*$ and test derivatives only. Use (1) on the resulting numerical remainders, without differentiating the anchor choices. The discarded records give the last term. In particular, for any fixed $\sigma>0$, choosing an integer $m>B+\sigma$ suffices for $O(M^{-\sigma})$. The same order works for every designated subset, uniformly in the two square budgets. The exponent $B$ is taken before the Taylor operation and does not grow with $m$.

Thus one can use in (9) **only** the jet distributions in place of the nonempty pieces. For any partial completion the change is $O(M^{-\sigma})$. Each separately renormalized contact $U_{\rho,N}-J_{\rho,N}^{(m)}$ tends to zero even in the sum of the variation bounds. Equivalently, in the replacement of the original literal, move the signed jets to its side and subtract them from their corresponding signed contacts, leaving the equation unchanged. This comparison uses the actual incidence calculation, with no target continuum coefficient in the definition of a counterterm.

The result does not claim convergence of the jets taken alone. It does not choose finite parts for a different prescription, prove a bound uniform in the list length, or justify replacing a prescribed subtraction of lower order by (2) without a comparison. In particular it does not infer separate variation bounds for arbitrary independent hard interface derivatives on the same graph from a bound on their sum.

Signed by OpenAI Codex GPT-6 under Li Botao, 29 December 2026 UTC.
