# Multiplication before the physical cohomology quotient

Li Botao (operator), OpenAI Codex. Research draft, 1 January 2027. The result is conditional on the analytic inputs below. No score or independent review is claimed.

## 1. Setting and result

Use the selected massless adjoint overlap theory of issue 305, with zero vacuum energy, four antiperiodic spin axes, trivial center background and the fixed-period limit taken first. All references to the lattice sources in this note use [revision 85af54a](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/85af54abab53d00d479fbf3de162ac8f8786f11e/n1/research). Write O for the subdirectory `overlap_adjoint_20261205` and R for `overlap_quantum_supercharge_rigidity_20261229`. Take the reflected convention of O/reduced_differential_20261228/First.md §1. Adjoin the unit to the centered separated fields modulo nulls and write $F_b$ for the increasing filtration by $\beta=w+n$. Here $w$ is engineering dimension and $n$ the left weight. Use degree $-2n$, so $q$ has degree one. Parity for Koszul signs is fermion parity. On homogeneous inputs the charge $c_{\rm ph}$ of $q$ is $-1$ modulo four. A map of degree $j$ below shifts $n$ by $-j/2$, charge by $-j$, and parity by $j$ modulo two. Its filtered output has dimension at most the sum of input dimensions plus $j/2$.

On a finite input cutoff let $L^j_m(k)$ denote the space of multilinear maps of arity $k$ with these shifts and an additional allowance of $m$ in the output dimension, equivariant for the opposite spin. The input is a tensor product of fixed finite filtered subcomplexes. We may also take their sum at bounded total filtration. Put
\[
 \partial f=qf-(-1)^j f q_\otimes .
\]
The tensor differential has the usual Koszul signs. Since $q$ raises the dimension by at most $1/2$, $\partial$ preserves each allowance. We use $\partial$ also before imposing rotation and charge equivariance, keeping only parity and the dimensional bound. Equivariance can be restored by compact projection with the indicated degree shifts. This projection intertwines $\partial$ since $q$ is a weight vector. All finite cuts are made on the actual filtered spaces, using homogeneous adapted bases, including $1$ of dimension zero.

**Theorem.** The spherical separated product defines a canonical class
\[
                    [\mu]\in H^0(L_0(2),\partial)
\]
compatible on every finite cut. Thus it has a filtered chain representative, unique up to filtered homotopy for this prescription. Under the additional three-point hypotheses below its class is unital, graded commutative and associative under composition. In particular, it induces products on the associated graded cohomology and the subsequent spectral sequence pages, with derivation differentials. This statement concerns the physical product. Identification with a specified perturbative marked kernel is a further question.

The two-point geometric idea comes from the [comparison branch at f3d21bb](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f3d21bbc0f2dc11e14680b18907e34231d986778/n1/research/overlap_holomorphic_twist_comparison_20261228), in particular the actual physical BM contour note and the joint nested-to-balanced note. The distinction here is that input variations are retained and even the primitive of the associator must respect the filtration.

### Inputs

* Use O/overlap_schedule_symmetry_dec26.md, Theorem 2, and the separated Ward identities on the null quotient. In physical complex coordinates choose opposite supercharges $H_i$ with $\{q,H_i\}=\partial_{\bar z_i}$ on point fields, absorbing the profile sign. They raise dimension by at most $1/2$. Separated correlators are smooth off diagonals. Use finiteness from First §2.
* Use O/overlap_schedule_expansion_dec27.md, Theorem 1, (2) and Proposition 3. At scale $t$, sum of dimensions $d$, order $v$, the error beside fixed distant words is $O(t^{v+1-d-\epsilon})$ and components of dimension $u$ are $O(t^{u-d-\epsilon})$. The uncentered scalar is kept separately. For a pair its bound at $u=0$ follows by reflection across the bisector, (30) and rotations. Unit inputs use the ordinary Taylor formula with derivatives of dimension at most one higher per derivative. Negative or empty output orders here have the zero field part. For two nonconstant inputs all orders used for expansions lie in the allowed range.
* For associativity also use the unequal-distance estimate of R/condensate.md, Lemma 11, for the finite triple and first-descendant lists at the orders used in §4, and the reflected error bound of Expansion, Theorem 3 and (30). The [polynomial separation bound](unequal-scales.md) now supplies this extension under the underlying marked-array estimates. Use separation by words in an open half-space and the reflected word bound as in R/condensate.md §§2,4. Specifically, a fixed far word with one additional field a distance comparable to $r$ from the separating plane has norm $O(r^{-A})$ for some finite $A$ independent of the inner expansion order. To see the bound, square the norm, expand that field with its reflection beside the separated far words and bound their scalar by (30). Choose the far words strictly inside their half-space with distinct points. Only finitely many choices are needed.

All errors are for the continuum separated functional. Constants may depend on cuts and detectors. No uniformity in the cut or limit exchange with a lattice spacing is used.

## 2. A chain product from the sphere

For $A,B$ use the average of $A(x)B(0)$ over $|x|=t$ with mass one. At a fixed basis pair of dimension sum $d$, expand through $d+m$ for an integer $m\ge0$. Call the local map $C_t^m$. It has the prescribed shifts by angular symmetry. Matrix coefficients may be extracted by fixed finite linear combinations of separated tests dual to the allowed local fields, including the unit. Such tests exist by the null quotient and finite dimension. They differ from any valid expansion by at most its error in fixed coordinates. One may average over the compact symmetries. All statements are therefore independent of measurable choices of expansions to the precision indicated.

Write $a=1-\epsilon$, $0<\epsilon<1$. In fixed coordinates,
\[
 \partial C_t^m=O(t^{m+a}),\qquad
 C_R^m-C_t^m=\partial B_{t,R}^m+O(t^{m+a}),\qquad t\le R\le 2t. \tag{1}
\]
For the first estimate move $q$ onto each fixed exterior test. The terms on the inputs give $C_t^m q_\otimes$, with their own actual dimension bounds. Their errors are still $O(t^{m+a})$. If an input variation drops dimension its expansion embeds into the assigned larger output. Apply separating tests for this entire output.

For the second estimate take the normalized closed Bochner–Martinelli form
\[
 K=c\,dz_1\wedge dz_2\wedge
 \frac{\bar z_1d\bar z_2-\bar z_2d\bar z_1}{|z|^4},
 \qquad \int_{S^3}K=1 .
\]
On spheres this is the angular measure by unitary invariance. As a map on inputs the antiholomorphic derivative of the separated product is the Hom differential of $(H_i A)(x)B(0)$. Indeed the variation of $B$ cancels between the two terms of the Hom differential and the first slot gives the anticommutator. Stokes gives the second formula with the primitive obtained by integrating $-K\wedge d\bar z_i$ times that descendant in the annulus, summed over $i$. The form has integrated absolute size $O(t)$. Expand the descendant through $d-1/2+m$, with input sum at most $d+1/2$. Its integrated error is $O(t^{m+a})$, also with the exterior tests varied. The resulting primitive is in $L_m^{-1}(2)$ and its component at excess $k=u-(d-1/2)$ satisfies
\[
                         |(B_{t,R}^m)_k|\le C t^{k-\epsilon}. \tag{2}
\]
The dimension of a component is always measured in an adapted basis. Moving to such a basis only mixes higher components into lower ones. Formula (1) does not differentiate an expansion error.

For $m=0$, project to $L^0_0/\partial L^{-1}_0$. The dyadic increments are summable by (1), and the same estimate compares intermediate radii. The limit is a cycle in this quotient in the sense that its induced differential vanishes. Select any representative $\mu$. Then $\partial\mu=0$ and
\[
       \operatorname{dist}(C_t^0-\mu,\partial L^{-1}_0)=O(t^a). \tag{3}
\]
This proves the binary statement, including naturality under restriction by uniqueness of the limit. Unit multiplication is the identity by continuity at a single point. If a single global representative is desired, successively choose representatives on increasing finite total input cuts. Their differences on the smaller cut are boundaries. Extend each correcting homotopy by zero on an adapted invariant complement of the smaller input and subtract its differential. The complement need not be a subcomplex. Output spaces at each input grade stay fixed. This gives compatible representatives.

## 3. Keeping the inner remainder through a second expansion

The following stronger form of (3) is needed. For fixed $m$ one has
\[
 C_s^m=\mu+\partial H_s+E_s,\qquad
 \|E_s\|\le C s^{m+1-\epsilon},\qquad
 |(H_s)_k|\le C s^{k-\epsilon}\quad(k\le m),\quad H_s\in L_m^{-1}(2). \tag{4}
\]
In particular the primitive can exceed its filtered bound, but its positive excess decays.

To prove this, take $s_j=2^{-j}s_0$. Write $C_{s_j}^m-C_{s_{j+1}}^m=\partial B_j+e_j$ as in (1). Decompose $B_j=B_j^++B_j^-$ into components of positive and nonpositive excess. The series of $B_j^+$ converges. Set
\[
 H_j=\sum_{i\ge j}B_i^+-\sum_{i<j}B_i^-,\qquad
 P=C_{s_0}^m-\partial\sum_{i\ge0}B_i^+-\sum_{i\ge0}e_i .
\]
Then $C_{s_j}^m=P+\partial H_j+\sum_{i\ge j}e_i$. Each component of $H_j$ obeys (2) summed as a geometric series, also at $k=0$ since $\epsilon>0$. The positive components of $P$ vanish by passage to the limit, since $\partial B_i^-$ has no positive components. Further, $\partial P=0$ by (1). Modulo $\partial L_0^{-1}$ the terms from $B_i^-$ vanish and the remaining tail from $B_i^+$ tends to zero. Since $C_s^m-C_s^0=O(s^{1-\epsilon})$ in the larger space by uniqueness and the power bounds, $P$ represents $[\mu]$ in the smaller space. Absorb a fixed filtered primitive of $P-\mu$ into $H_j$. One more annulus proves (4) at any intermediate $s$.

## 4. Comparing the two nested products

Keep $B$ at the origin, $A$ at $x$, $C$ at $y$, with the order of fields $A,C,B$. Write $d$ for the total input dimension for each basis triple. Use the spherical average in each moving variable. We first compare radii $(r,s)$ and $(s,r)$ where $s=r^{1+\eta}$. Expand the triple through $d$ and call its averaged local map $T_{r,s}$. The same rule defines $T_{s,r}$. Then
\[
        T_{r,s}-T_{s,r}=o(1)\pmod{\partial L_0^{-1}(3)}. \tag{5}
\]

Here are details of the comparison. First forget all symmetry conditions except parity and the dimension bound on the Hom spaces. It suffices to test by any functional $\lambda$ annihilating the enlarged boundary space. After angular averaging, equivariant projection takes these enlarged boundaries to the required boundaries. For each input component realize the corresponding output functional on fields through $d$ by a fixed combination of separated words. Let $f_r(z,z')$ be the sum of these actual evaluations at $(x,y)=(rz,rz')$, before angular averaging. On a fixed bounded set with all three scaled distances at least $c r^\eta$,
\[
               |\bar\partial f_r|\le C r^{1-\epsilon_0}. \tag{6}
\]
Indeed, for either variable differentiate the actual correlator. The result is $r$ times the Hom differential of the appropriate descendant, with the sign for passing earlier factors. Expand this descendant through $d-1/2$ beside the chosen words and their variations. The error before multiplying by $r$ is $O(r^{-\epsilon_0})$. Its local term is killed exactly by $\lambda$ since it is the differential of a map in the enlarged degree $-1$ space. The same expansion is used across all terms of the differential. No bound on the unprojected derivative is required. Choose $0<\epsilon_0<1$ and $\eta$ strictly smaller than the allowances of Lemma 11 for all these lists and the original triple. This absorbs any fixed $c>0$ and bounded enlargement of the shape domain.

For completeness, (6) implies that both averages equal the same number up to $O(r^{1-\epsilon_0})$. For each configuration choose a common unitary frame in which all three differences have second component of modulus at least a fixed fraction of their norms. A finite collection of frames suffices by compactness of triples of unit directions and avoidance of three complex lines. Apply one-variable Cauchy–Pompeiu successively in the first components of the two variables, on circles of distinct radii 3 and 4. The second components protect the three distances on both discs. Then apply it in the second components on the same respective radii. The first components on their circles now protect all distances. The Cauchy error kernels have uniformly bounded integrals for arguments of modulus at most one. Thus the value equals a holomorphic function on the smaller product of balls, given by the four boundary integrals, up to the error in (6). The functions for different frames agree to this precision on the configurations under consideration. To justify use of one frame on the entire set, choose a single comparison torus with small fixed radii in a generic frame. Choose the largest individual coordinate radius for each vector along a direction with nonzero second projection in every frame, make the two largest radii well separated, then make the other two sufficiently small. On this torus all required projections for every frame are bounded below, so all the functions agree there to the stated accuracy. The maximum principle gives agreement inside the torus. To extend the comparison to the full unit balls, one may instead choose the integration radii in the preceding four Cauchy formulas larger from the start. Scale the comparison torus so its smallest radius exceeds one, and choose the integration radii successively larger than its maximum vector norm with fixed margins. All constants remain fixed. Each holomorphic function has double spherical mean its value at the origin, independent of both radii. The actual averaged evaluations differ from the tests of the local expansions by $O(r^{1-\epsilon_0})$. This proves (5).

### Replacing the inner sphere

We prove
\[
         T_{r,s}=\mu(A,\mu(C,B))+o(1)
                     \pmod{\partial L_0^{-1}(3)}. \tag{7}
\]
Here and in (5) convergence is in the quotient norm. The main issue is that raw coefficients of an inner boundary can diverge.

Choose a small $\eta$ as above, further requiring $\eta D<1/4$ for a bound $D>1$ on all inner sums plus two. Choose $\epsilon>0$ so small that
\[
 (1+\eta)(1-\epsilon)>1,\qquad (2+\eta)\epsilon<\min(\eta/2,1/4).
\]
These choices precede the inner order $m$. Use the error exponent $\epsilon$ in the two-point estimates, independently of $\epsilon_0$.

For outer direction $e$, put a plane halfway from $0$ to $re$ normal to $e$. Test with a separating family strictly on the outer side, away from the cluster. A fixed plane normal works for each small patch of the sphere with both margins comparable to $r$. Finitely many patches and families suffice by compactness. For input dimensions $b=w_C+w_B$ and $w_A$, the inner remainder at order $b+m$ costs at most
\[
       C r^{-A_0} s^{-b-\epsilon}(s/r)^{b+m+1}
\]
by the reflected estimate and Cauchy–Schwarz. Here $A_0$ is fixed by the outer tests and fields, independently of $m$. The distance condition follows from $(1+\eta)(1-\epsilon)>1$. Choose $m$ sufficiently large to make this bound $o(1)$ for every input. This use of the inner expansion is valid with the same coefficients as in §3. Changing the section by $O(s^{m+1-\epsilon})$ at top $b+m$ costs at most $C r^{-A_0-b-m-\epsilon}s^{m+1-\epsilon}$ by (30), which also tends to zero on increasing $m$.

In the inner expansion substitute (4). The term $E_s$ contributes $o(1)$ by the same last estimate. The term $\mu$ gives $C_r^0(A,\mu(C,B))$ up to $o(1)$ after averaging, hence gives the right side of (7) by (3) and $\partial\mu=0$. For the middle term put
\[
             G(x)=(-1)^{|A|} A(x) H_s(C,B)(0).
\]
As a separated map its Hom differential is exactly $A(x)(\partial H_s)(C,B)(0)$. This cancels the variation of $A$, including when $A$ is unclosed. Expand $G$ through $d-1/2$, where $d=w_A+b$. For a component of $H_s$ of dimension $b-1/2+k$, the word error, also against varied testers, is bounded by
\[
      C s^{k-\epsilon} r^{1-k-\epsilon}
        = C r^{1+\eta k-(2+\eta)\epsilon}=o(1). \tag{8}
\]
Indeed $k\ge-D$, with no restriction from its positive end. For each varied input use its own assigned dimension, so the same estimate applies when the variation drops its top. Thus this entire term is represented up to $o(1)$ by the differential of a local map of degree $-1$ **with zero allowance**. These expansions can be chosen once for all patches by uniqueness. The patch tests show the difference from the direct triple expansion is $o(1)$ as a local vector, uniformly in the outer direction. Integrate and project equivariantly. This proves (7). For unit inputs the same estimates follow by ordinary local Taylor expansion, or by retaining the unit at its marked position. In particular a Taylor remainder evaluated across the plane is bounded by (30) applied to the next derivatives along the segment.

Interchanging the moving fields gives $T_{s,r}=(-1)^{|A||C|}\mu(C,\mu(A,B))$ in the same limit. Hence left multiplications graded commute up to filtered homotopy. Taking $B=1$ gives graded commutativity. Applying it to the outer multiplication and then interchanging the two left multiplications gives associativity with the Koszul signs cancelling. This completes the proof.

## 5. The first physical lowering map

Use the finite filtered cancellation in First §2. Transfer $\mu$ by chain inclusion and projection. The intervening pair contraction preserves filtration, so changing it changes the product by filtered equivalence. In reduced coordinates a component of the product has $N_{\rm out}=N_1+N_2-4s$, $r_{\rm out}=r_1+r_2-4s$ for $s\ge0$, by $2n=N-r$ and charge. The differential has shifts $(-4s,1-4s)$. Write $D_0,D_1$ and $M_0,M_1$ for their first two components. The index here counts filtration drops, independent of loop order. Then
\[
 D_1 M_0-M_0(D_1)_\otimes
       =M_1(D_0)_\otimes-D_0 M_1 .
\]
Thus $d=[D_1]$ is a derivation on $E=H(D_0)$ for the product induced by $M_0$. The same conclusion on later pages follows by multiplying representatives whose differentials drop by the specified filtration amount and applying the chain rule before projection. A filtered homotopy changes such a product by a boundary and terms in lower filtration, hence induces the same page operations.

Only §§1–2 are needed for the derivation. This separation matters if the unequal-distance estimate is revised.
