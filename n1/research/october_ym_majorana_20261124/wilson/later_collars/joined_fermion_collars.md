# Joint contraction of arbitrarily strong Majorana collars with all covariance paths

Human operator Li Botao. OpenAI Codex, 24 November 2026. The complete fixed-center Gaussian can be used through a rough collar even if the physical, uncompensated matrix is singular there. The following contraction charges its entire rough polynomial to the same positive gauge collar measure before the connected expansion. It applies at any depth with the stated complete rooted row bounds.

## Connected coefficient estimate

Use a product gauge reference on cell variables. It may include normalized bounded-support good fields and orbit Haar variables. As in the physical hard-component formula, select mutually collar-disjoint bad sets with measures on their full collars, together with at most one occurrence of each chosen weak factor. A weak factor or a bad measure may have coefficients in the original *unintegrated* fine Majorana Grassmann variables, all external fields, and a complete coarse Taylor algebra. Every elementary polynomial or measure has even total Grassmann parity. Every dependence of its coefficients on integrated gauge or orbit variables belongs to its declared support. Any remaining exterior arguments are fixed parameters. Distinct weak factors may overlap. A core $Y$ is its complete connected support before subsequent Gaussian attachments. Let $w(Y,I)$ bound the coefficient norm of its ordered fine-generator monomial $I$, including all of its other marks. For a bad measure take coefficient total variation integrated on its collar, uniformly in its other declared gauge arguments and fixed parameters. Assume pointwise factorizable majorants for distinct disjoint elementary measures, as in the physical good/bad decomposition; exterior functions can instead be dominated before integration by their deterministic coefficient envelope. Put

$$
 \nu=\sup_y\sum_{\substack{Y\ni y,I\\\text{core occurrences}}}
                  e^{3b|Y|}w(Y,I)H^{|I|}.
 \tag{1}
$$

Here $b>0$ is the spatial exponent and $H$ will be chosen below. Each fine coordinate includes a site, a spin component, and an adjoint color component. Integrate the common normalized Majorana Gaussian with covariance $G C^{-1}$ after the physical shift $\lambda=\xi+\sqrt3GQ^\dagger\chi-GC^{-1}\eta_*$. The orbit factors on $\eta_*$ remain in each actual source atom. Take true connected support expansions for the covariance and both shifted means. A covariance atom has both its endpoints in its support. A shifted-mean atom has its original fine leg and its true field/source endpoint and path in its support. Use the complete absolute coefficient envelope of each atom, with the retained radius two and actual marked radii.

For a leg labeled $i$ let its available attachments consist of all its shifted-mean atoms and all its outgoing covariance atoms, the latter with weight $1/2$. Write $s(A)$ for the support and $u(A)$ for the envelope including this weight. Choose $H\ge1$ so that

$$
 H\ \ge\ 1+\sup_i\sum_{\substack{A\ \mathrm{from}\ i\\\text{attachments}}}
             e^{3b|s(A)|}u(A),\qquad
 H\ \ge\ \sup_x\sum_{\substack{i,A\ \mathrm{from}\ i\\x\in s(A)}}
             e^{3b|s(A)|}u(A).
 \tag{2}
$$

Both bounds are finite at the positive exponents of the [compact interaction algebra](../../../stage40_followup_20261124/extraction/global_compact_interaction_algebra.md), using its actual row and support-root estimates. A directed covariance choice specifies its second labeled coordinate. The single extra option of weight one in (2) is an incoming leg, whose partner must be chosen elsewhere in this or another selected label.

An enlarged label consists of its core monomial and one such choice at every fine leg. Its support is the union of the core and all its chosen attachments. It is connected since the originating site belongs to both. Its majorant is $w(Y,I)$ times the product of the chosen weights. The full enlarged elementary rooted sum at exponent $3b$ is at most $2\nu$. Indeed the root in the core costs at most (1) by the first inequality in (2). If the root $x$ is in an attachment, choose its leg $i$. For this $i$,

$$
 \sum_{\substack{Y,I\\i\in I}} e^{3b|Y|}w(Y,I)H^{|I|-1}
 \le \nu/H .
$$

Every such core contains the fine site of $i$, and a canonical monomial has at most one occurrence of that coordinate. Now sum the weight of this distinguished attachment over $i,A$ through $x$ by the second inequality in (2). All other legs cost at most $H$ each. This gives the second $\nu$, with no collar-volume or external-degree factorial.

In the exact sum discard collections whose original fine monomials multiply to zero through a repeated fine coordinate. Apply the shift separately to the remaining distinct coordinates. In Wick's rule, orient each contracted pair in both ways with weight $1/2$ per orientation, using the appropriate Pfaffian permutation sign for its ordered endpoints. The two orientations yield the same signed contraction since the covariance is skew. Give its covariance attachment to the outgoing leg and match the incoming leg of the stated coordinate. The other coordinates take their chosen shifted means. Each Wick term is reproduced with total weight one, including internal pairings and the empty matching. Impose equality of the two endpoint labels, exactly one partner per incoming/outgoing choice, nonrepetition of original weak labels, original collar-disjointness and every original hard condition.

Group a valid collection by overlaps of the enlarged supports. A matched pair cannot cross two different components because its outgoing support contains its incoming endpoint. A repeated fine coordinate, colliding original label or intersecting hard collar would also belong to one overlap component. All matching and compatibility tests are consequently internal to the components. The full Wick sign factors upon moving disconnected *even* factors past one another: equivalently, pairings confined to disjoint groups give the product of their separate normalized Gaussian expectations after permuting the original even factors by group. The remaining integrated exterior polynomials are even. The ordinary product gauge measure and the disjoint elementary collar measures then factor by the enlarged components as well. Discarding the compatibility tests in the positive tree bound only increases it.

The two rooted tree inductions of the [one-copy logarithm](../../../stage40_followup_20261124/extraction/one_copy_connected_logarithm.md) now apply to the enlarged labels. If $2\nu\le b$, the connected activity bound at $2b$ and the connected logarithm bound at $b$ are each at most $2\nu$, including all scalar, marked and higher retained coefficients. Further nonfermionic labels use their ordinary elementary weights. An extra commuting mark on bad labels or analytic soft tests can be included inside $w$ with its chosen radius. This result avoids normalizing by the integrated scalar of any individual rough collar, which can vanish.

## Uniform later-depth fermion input

Use the actual repeated free family $D_j^{\rm cov}$, covariantized by the source's complete coordinate-path prescription at all real gauge links. Let $U_*(V)$ be an intrinsic small-curvature gauge center at which the complete inverse of

$$
 L_*(V)=D_j^{\rm cov}(U_*)+m+Q^\dagger Q
$$

has the uniform complete row and support-root bounds, as in the [curved operator proof (5)–(7)](../../../stage35_followup_20261124/gauge/curved_operator_extension.md) on its mass/gap domain. This reference is a function of the output coarse field. It is independent of the remaining fine integration links, including bad ones. Completing the square with this reference keeps its absolute $3^{-6V_c}\operatorname{Pf}(CL_*)/\operatorname{Pf}C$, its full retained quadratic, its mixed original sources and coincident contacts. Keep the exact physical compensator

$$
 -\tfrac12\lambda^TC[D_j^{\rm cov}(U)-D_j^{\rm cov}(U_*)]\lambda
 \tag{3}
$$

in the gauge integral. This identity works on the entire compact fiber. In particular the curvature-penalized reference and its strong on-site opposite factor, if used as an intermediate factorization, cancel *before taking absolute values* to (3). At $U=U_*$, (3) vanishes at each matrix entry. The reference need never approximate the physical Pfaffian away from this center. A signed mass can be included whenever the displayed lifted center is accretive on its proved domain.

The [free-family coefficient bound](../../../stage40_locality_20261124/review/all_compact_curvature_gap.md) gives $\|D_j(z)\|\le4e^{-\sigma|z|_1}$ uniformly in $j$. Each transported term in (3) has length $|z|_1$ plus its endpoints and the declared center-dependence supports. On real compact fields a difference of two path transports has operator norm at most two. On good input links whose group distances from $U_*$ are at most $r_1$, the telescoping difference of their adjoint products is bounded by $2|z|_1r_1$. On complex coarse charts, take complete local coefficient norms of the same ordered products: telescoping costs a factor $\ell$ and at most $e^{c s\ell}$ per path length $\ell=|z|_1$, for positive small coarse radius $s$, excluding the explicit fine difference $r_1$. Shrink the coarse radius to fit the actual center support construction, or use the finite-center enlarged supports and their incidence factors as in the first-block budget.

Consequently, for local uniform input/reconstruction geometry, the full before-attachment $H$-norm of (3) is bounded by a finite $C H^2$ per fine site on arbitrary compact fields, $C H^2r_1$ on all-good short paths, and $C H^2e^{-cK}$ for the long paths of length exceeding $K$, for some depth-independent $C,c>0$. Indeed the absolute sum over paths of length $\ell$ and possible roots costs a polynomial in $\ell$ multiplying $e^{-\sigma\ell}$; choose the background and spatial path weights below $\sigma/2$. With an enlarged support ball of $v$ cells per path step, one uses $3bv<\sigma/4$, includes its $v$-fold root incidence in $C$, and counts all winding offsets. On a rough collar $\Gamma$, assign each short path touching one of its bad centers to that unique collar, enlarged to contain the complete short support. The exponential of their sum costs at most $\exp(C H^2|\Gamma|)$ in the *unintegrated* Grassmann coefficient norm by submultiplicativity. This is finite, uniform in reference depth for common geometry, and can multiply the integrated underlying gauge-collar measure in (1). The physical zero-mode-saturating source terms continue to participate in the same matching.

This proves joint contraction and the full **fermionic** scalar compensation for the stated later-depth reference class, conditional only on the independent gauge-collar elementary bound and admissible scalar/interaction budgets in (1). The scalar *gauge* action difference $(S_j^+-S_j)/g^2$ in the positive compact gauge reference is a separate term of the original density. The bound $S_j^+\ge(\alpha/722)S_W$ does not control the original weight after that scalar term has been restored. An estimate on this original gauge weight on unrestricted rough collars, with scale-compatible exponents, is still required.
