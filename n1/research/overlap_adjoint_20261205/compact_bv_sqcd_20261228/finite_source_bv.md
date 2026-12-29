# Finite quantum master equations for any prescribed source coefficients

## 1. What is finite

Consider the operations and connected functional in [Global ghosts](simple_bv.md) (5)–(9), including their SU(2) instance in [Rigid ghosts](physical.md). The result below is algebraic given those data. In particular all the physical hypotheses needed for the input coefficients are still in force. A finite list of arbitrary compact smooth profiles can be used in a **finite-dimensional** source BV algebra with the full supersymmetry square. This computes all the specified Taylor coefficients, including higher contacts, up to any specified finite order. It includes the connected vacuum functional. There is also a trace prescription directly on the original sources in section 3. These assertions have different meanings.

Write $B_m$ for the graded space of single slots of multiplicity $m\ge 1$. It includes the products of a local label with a test profile, their finite sums, and the single scalar slot $\mathbf1_m$. Keep the test jet convention of Global ghosts, so representatives and null inputs are available. In particular a profile-derivative coordinate can be carried as such, without integrating its derivative through a further product. We use only the following properties.

* The source derivations $L_X$ have no constant term. Their polarized products map a list in $B_{m_1},\ldots,B_{m_l}$ to one element of $B_{\sum_i m_i}$. The dual signs are those in Global ghosts. These maps take an algebraic tensor to a finite sum. For a scalar output use a coefficient of the scalar slot.
* The graded brackets are (7) there. The connected series $W$ has zero constant and is annihilated by every $L_X$.
* For the particular filtration bound, let $e_X=1$ for either odd generator and $2$ for translation. Each output has top at most $4+\sum(\Delta_i-4)+e_X/2$. This bound is not needed for the algebraic assertion.

Fix $M\ge1$, $K\ge 0$. Use an even indeterminate $u$ for the number of generator steps, charging a translation two steps. Give $u$ ghost number zero. Put
$$
 s(u)=u x^\alpha L_{\mathsf q_\alpha}+u y^{\dot\beta} L_{\bar{\mathsf q}_{\dot\beta}}
       +u^2 \tau^\nu L_{\mathsf p_\nu}
       -a x^\alpha t^\nu_{\alpha\dot\beta} y^{\dot\beta}
                                                 \partial^L_{\tau^\nu}.           \tag{1}
$$
In particular the last term has **no** power of $u$. Thus $s(u)^2=0$ as a polynomial in $u$, and $s(u)W=0$.

Specify a finite homogeneous set of seed vectors in each bidegree $(m,k)$, $1\le m\le M$, $0\le k\le K$. Start by putting their spans in $B_{m,k}\subset B_m$. In order of increasing $k$, enlarge the spans by the outputs for each generator applied to inputs from $B_{m_i,k_i}$ with
$$
              \sum_i m_i=m,\qquad \sum_i k_i=k-e_X.                   \tag{2}
$$
Take all ordered homogeneous basis inputs, including repetitions. There are finitely many choices since $l\le m$ and every $k_i<k$. This gives finite-dimensional graded subspaces. For example, if every seed has top at most $4+C m+k/2$, $C\ge0$, the same is true after enlargement by addition of the filtration bounds. Arbitrary complicated smooth profiles cause no finite-rank assumption on differentiation. We can include both $f$ and $f'$ at different steps, without requiring a finite-dimensional subspace invariant under all derivatives.

Take **independent** coordinates $j_{m,k}$ in each of these spaces, even for overlapping subspaces, and keep the ghosts $x,y,\tau$ single. Evaluate a general source at
$$
     \mathfrak j=\bigoplus_{m=1}^M v^m\sum_{k=0}^K u^k j_{m,k}
     \quad\hbox{over }\ \mathbb C[u,v]/(u^{K+1},v^{M+1}).            \tag{3}
$$
The second even variable $v$ records multiplicity. The underlying coordinate ring for the $j_{m,k}$ and ghosts themselves is an **ordinary** polynomial superalgebra, free of $u,v$. Denote evaluation by $\mathrm{ev}$. Define an odd derivation $d$ there. On ghosts take (1). For a linear coordinate $\ell$ of $B_{m,k}$ extend it to $B_m$ as a homogeneous functional $\tilde\ell$ and put
$$
                  d\ell=[v^m u^k]\ \mathrm{ev}\,(s(u)\tilde\ell).
                                                                          \tag{4}
$$
The right side uses only lower steps and is independent of extension by (2). The same argument gives the identity
$$
                     d\,\mathrm{ev}\,F=\mathrm{ev}\,(s(u)F)              \tag{5}
$$
on linear functions. Indeed an arbitrary linear function restricts at every allowed bidegree, and no omitted component can contribute outside those bidegrees inside the indicated quotient. The polynomial chain rule then gives (5) at each finite Taylor order. More explicitly, at a fixed coefficient the two sides use the same sum of substitutions in successive argument slots, with the sign for crossing the preceding arguments. This proves it also for multilinear forms of infinite tensor rank. All evaluated arguments and their variations here range over finite-dimensional spans. A coefficient at order $m$ uses only Taylor orders $\le m$.

Applying (5) twice on an extended coordinate and extracting its coefficient proves $d^2=0$ **on the free polynomial superalgebra**. Applying it to $W$ gives
$$
          d W_{m,k}=0,\qquad W_{m,k}=[v^m u^k]\mathrm{ev}\,W.           \tag{6}
$$
One may take any linear combination $W_f$ of these polynomials. For recovering the chosen multiplicities separately one keeps the coefficients marked.

## 2. Finite BV identity and readout

Use all independent coordinates and the rigid ghosts as $b^i$, with parity $p_i$, and add their antifields. Use the flat density, bracket and left derivatives of [BV](bv.md#1-conventions-density-and-gauge-sector). Then
$$
 \begin{split}
  S_f &= W_f+\sum_i(-1)^{p_i} b_i^*\, d b^i,\qquad
       \tfrac12(S_f,S_f)=0,\\
  \Delta S_f&=0,\qquad
         \Delta\exp(S_f/\hbar)=0 .                                    \tag{7}
 \end{split}
$$
The bracket statement follows from (5)–(6). The divergence is zero even before summation. Each $d j_{m,k}$ depends only on ghosts and smaller $k$, $d\tau$ depends only on $x,y$, and $dx=dy=0$. This also proves the last identity, with the exponential in formal total coordinate order and $\hbar$ invertible. The ghost polynomials need no integral or convergence at infinity.

To read an $l$-linear Taylor coefficient, put all $l$ inputs at $(1,0)$ with independent polarization parameters. In $W_{l,0}$ take the mixed coefficient in those parameters. With the same inputs differentiate the antifield term at $(l,e_X)$ and extract the corresponding ghost. This gives the full polarized $X$ output, undoing the explicit transpose and cotangent signs. A tensor of odd arguments uses distinct odd parameters. A numerical contact is read at the scalar output. More generally repeated substitutions with total number of steps at most $K$ use precisely (2). Choose $K\ge 2$ to see the mixed supersymmetry bracket. For a fixed Taylor order this small choice already recovers all single applications **and** the cancellation of a pair of odd operations against the translation term. Larger $K$ tests longer words, including commutation with translations.

One may increase $M,K$ and include further seeds, preserving all old subspaces by inclusion. The lower bidegrees of the variation depend only on their prescribed predecessors. At fixed bidegree the older coefficients therefore agree under the corresponding restrictions, with outputs in the old subspaces on the old inputs. This is a coefficientwise statement. For instance setting new higher-$m$ sources to zero in a sum with a larger upper multiplicity still leaves terms of larger Taylor degree in $j_{1,0}$. One should keep the specified coefficient range in a comparison. Nor does $u=1$ define evaluation on the quotient in (3). The construction separates steps, gives actual finite master actions, and reads the original coefficients by polarization. It makes no finite approximation claim for integrating all original fields.

## 3. A trace prescription on the unexpanded sources

For this result use the **original** $s=s(1)$ of the untruncated polynomial (1) and the full $S$ of Global ghosts (8). Use complements invariant under the finite group of proper signed spin permutations. This is possible degree by degree by invariant inner products, since the null spaces are invariant. In fact only the lift $I$ of $x\mapsto -x$ is needed here. Its action on a smeared slot includes reflection of its profile about the origin. It has finite order, preserves parity and multiplicity, fixes the scalar, and acts by
$$
     I\,R^{(1)}_{\mathsf p_\nu}\, I^{-1}=-R^{(1)}_{\mathsf p_\nu}.
                                                                          \tag{8}
$$
This follows either from the current flux or (3) of Global ghosts on a singleton. The center of a field is fixed by the spacetime symmetry used for centering. A null component of a derivative contributes no singleton by Equation contacts. Thus (8) holds on the original input spaces with values in the chosen output representatives, also on null inputs.

Use a finite-rank projection $\Pi$ on the single-slot spaces preserving multiplicity and parity, commuting with $I$, with identity on the rigid ghosts. These projections can contain any finite lists. Take invariant spans of their finite orbits inside the appropriate spaces, include the desired scalar slots, and average a retraction. On compact smooth test functions continuous retractions onto finite spans exist by finite-dimensional duality with test pairings. Use the directed prescription of requiring the image to contain successively specified finite vectors. Define $\Delta_\Pi$ to be the flat contraction with $\Pi$ between the coordinate and antifield derivatives. In a basis adapted to image and kernel do the usual sum in the image alone. This operator squares to zero, and its bracket makes the same restricted contractions. At any order set the antifields by finitely many pairings as in Global ghosts.

For **each** such projection,
$$
                              \Delta_\Pi S=0 .                         \tag{9}
$$
Indeed $W$ has no antifields. In differentiating an $l$-ary term of $s j$ for $l\ge2$ its output multiplicity strictly exceeds the multiplicity of the differentiated input. No such derivative can contribute to this trace. In particular this works for all nested diagonal contacts and all their orders of differentiation. At arity one the odd generators exchange parity before the spinor ghost is applied, so they have zero diagonal. The even translation generator changes sign on conjugation by $I$. The finite trace in **each** parity space of the projected unary map is therefore its own negative. The same is true on the graded transpose. The ghost terms give zero directly. This proves (9) without a cancellation of divergent traces.

For any specified finite list of source arguments and output pairings,
$$
  \tfrac12(S,S)_\Pi=0,\qquad \Delta_\Pi e^{S/\hbar}=0                \tag{10}
$$
on the specified coefficients once the images are sufficiently large. In fact exactly one contraction is needed in each bracket term. On this list there are finitely many possible inner outputs on the subsets, with all generator choices. They belong to the image on enlargement, so inserting the projection changes no one of them. Now apply Global ghosts (9). The exponential assertion follows coefficientwise by (9) and the bracket product rule, enlarging for the finitely many sublists. This proof is on algebraic tensor tests. The resulting bracket on these tests is the zero distribution and has a unique continuous zero extension to joint tests. We have not asserted uniform bounds for arbitrary projections on nontensor tests. Nor does an arbitrary fixed $\Pi$ close under the entire bracket. For strict finite-polynomial identities use (7).

The distinction matters for a cutoff which identifies multiplicities, or projects onto profiles breaking inversion. Such a cutoff need not retain (9). The prescription proves an identity in the stated coordinates with their flat volume and symmetries. It is no assertion about the Jacobian of a singular change of BV variables or the original lattice measure.

## 4. A nonlinear test case

Let $U,V,L$ be even coordinates and $\psi$ odd. Write $A=V+UL$. Use one pair of odd derivations and one translation with
$$
 \begin{array}{c|rrrr}
            &U&\psi&V&L\\ \hline
     q      &\psi&0&-\psi L&0\\
     \bar q &0&A&0&0\\
     p      &A&0&-A L&0 .
 \end{array}
$$
In $U,\psi,A,L$ these have respective nonzero entries $qU=\psi$, $\bar q\psi=A$, $pU=A$. Thus $\{q,\bar q\}=p$ and the remaining brackets vanish. Both $A$ and $A^2$ are invariant. In the displayed coordinates the mixed bracket must produce the cubic entry $-UL^2$. The unary translation has zero trace by flipping the sign of $U$ in the linear coordinates. Nonlinear entries tested by inserting a source instead of an antifield include terms with one $U$ and two distinct $L$ polarizations. None of these may be dropped at multiplicity three.

[The exact check](check_source_jets.py) forms (3)–(7) for this example, computes the odd square, the BV bracket and the trace by independent polynomial derivatives, and checks failures with changes of signs and terms. It exercises the source algebra. Its coefficients are illustrative and do not stand for the interacting correlation functions.
