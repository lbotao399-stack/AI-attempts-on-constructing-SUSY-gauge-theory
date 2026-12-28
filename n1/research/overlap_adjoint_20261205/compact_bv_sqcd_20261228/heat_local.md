# Fixed-spacing infinite-volume SQCD with local marks

Use the action and hypotheses of [Heat action](heat_action.md) and [Positivity](heat_positive.md), including the strictly positive one-site lower bound. All data in this note, in particular the lattice spacing, coupling and finite heat lengths, are held fixed. We allow every even rectangular box with periodic gauge and boson fields and the four AP signs. No small-coupling expansion is needed.

## 1. Local limit

Write $\omega_{\boldsymbol n}$ for the normalized finite functional. For a fixed box $B\subset\mathbb Z^4$ and all its internal bonds, use the bare boson measure
$$
           d\mu_B=\prod_{x\in B}d^{2n}\phi_x
                       \prod_{e\text{ internal}}dU_e
$$
with $n$ the complex scalar dimension. Take the coefficients of the local Grassmann marginal, equivalently the functionals on every ordered monomial of the local fermions, **including the independent auxiliaries**. They are signed or complex densities $f_{B,I}$ with respect to $\mu_B$.

**Theorem.** Assume the onsite potential and gauge weight are smooth, with derivatives of the potential of at most polynomial growth, as in the polynomial confining examples. Fix the local frame of the AP shifts away from $B$. For any fixed mixed derivative $\partial^\alpha$ using invariant group derivatives and real scalar derivatives, there are finite constants independent of the containing periods such that, at sufficiently large sides,
$$
    |\partial^\alpha f_{B,I}(U,\phi)|
       \le C_{B,I,\alpha}\prod_{x\in B}
               (1+\|\phi_x\|)^{d_{B,I,\alpha}}e^{-V_s(\phi_x)} .   \tag{1}
$$
In particular on a common subsequence of **any** boxes with minimum even side tending to infinity the marginals converge in all local smooth norms and in total variation with all fixed polynomial weights, also for their indicated derivatives. The limiting lattice Schwinger functional is normalized, translation and gauge invariant, graded, reflection positive, and has bounded translation-invariant distributions of each fixed family of translates of local polynomial observables. Its time translation on the positive-half Hilbert space is a self-adjoint contraction. The proof does not imply a unique state or a continuum limit.

The estimates include insertions supported inside the boxes at specified fractions of the auxiliary heat time, as defined in section 3. This is useful because differentiating a four-dimensional kernel need not give a finite-range matrix. A local variation of the Wilson **generator** does have bounded support in the heat representation.

## 2. A reflection estimate without an aspect-ratio assumption

Here is the finite geometry used below. It also controls products of local measurements at distances which grow with the volume. Call a measurement supported in a box if its entire list of reads is there, including the endpoints of bonds and the variables of any local weights that it replaces. Suppose we have a product of finitely many such measurements with the following two properties.

* For cuts avoiding their supports in a given direction, the modulus of the normalized evaluation $E$ satisfies
$$
                       |E|^2\le |E_+|\,|E_-|,                        \tag{2}
$$
where $E_\pm$ retain the measurements on that side and their reflected copies. Empty measurements give evaluation one. Keep the entire set on a side together, including any internal ordering. The property continues after reflection.
* After such copying, including copying in different directions, the resulting full normalized evaluation is bounded by $C^{\mathcal V}$ with $C\ge1$ independent of the sizes.

For axis $\mu$ write $L_\mu\ge1$ for the **sum of the side lengths** of the original measurement boxes along that axis, counted in lattice rows. Then
$$
               |E|\le C^{\prod_{\mu=1}^4(4L_\mu^2)} .              \tag{3}
$$
We do not require a tiling by the measurement boxes.

**One direction.** On a circle of length $N$ combine intersecting projections of measurements into disjoint intervals, splitting at gaps. Consecutive intervals may also be combined, so their number $m_0$ and each length are at most $L=L_\mu$. Treat each such interval with all its measurements as one object. Use only cuts between these objects, simultaneously at two antipodal edges. The objects can be copied, remaining disjoint in this direction, and each copy counts as one object, even when it abuts another. Define $M\ge1$ to be the maximum modulus over these replicated configurations, including the initial one and the empty one. There are finitely many positions and contents up to phases of modulus one, with reflections in a single direction and an AP sign. Equivalently use a closed family allowing all placements of nonoverlapping copies of the given objects with these orientations and boundary signs.

We claim
$$
                      \log^+|E|\le (4 L^2/N)\log M .                \tag{4}
$$
For $N\le4L$ it is immediate. Otherwise take the largest $\lambda$ of the logarithm of the modulus **per object** among nonempty configurations, assigning $-\infty$ to zeros. If $\lambda\le0$ there is nothing to prove. Choose an attaining configuration of largest count $k$. On any permissible cut with $r$ objects on one side the two new counts are $2r,2(k-r)$. By (2) and the definition of $\lambda$ both nonempty sides after doubling must attain $\lambda$, since the average count is $k$. Maximality of $k$ requires **every** permissible cut to split the count equally.

If $k<N/(4L)$, project the intervals onto the circle of length $N/2$. Their total covered length is at most $kL$, with at most $k$ gaps. Thus there is an empty projected gap of at least $L$ rows. Cut at its beginning and the opposite edge. In positive order these edges are both followed by at least $L$ empty rows. At least one of them is immediately preceded by an object, by the choice of gap endpoint. Retain and reflect the half **ending** at this object. On the doubled circle there are still at least $L$ empty rows after the start of the retained half, while right after its end lies the mirror of the last object, of length $l\le L$. Slide both cuts forward by exactly $l$ rows. Both are permissible. The shifted half now contains one more object, contradicting equal splitting for the attaining doubled configuration. This proves $k\ge N/(4L)$. Hence $m_0\lambda\le(4L^2/N)\log M$, giving (4).

**Iteration.** In an unused direction the projected support after any previous reflections is still a subset of the original projected intervals. Its connected runs have total length and count at most the original $L_\mu$. The copies of measurements can be regrouped using just those runs. At a given site the multiplicity of overlapping measurements never increases through a cut, because each side is used together and the two resulting halves are disjoint. Apply (4) successively to bound each maximum by the maximum in one more direction. The denominator is the volume $\mathcal V$ after all four operations, canceling the exponent in the second hypothesis. This proves (3). One may always take the family generated just by reflection steps, with the individual copies distinguished. In particular there is no need to permute overlapping operators within a product.

## 3. Applying the estimate to the interacting integral

The forward and reflected open-half integrals of Positivity section 2 are sesquilinear with a common positive kernel, before and after normalizing. Cauchy–Schwarz gives (2). In this proof one may leave all crossing links integrated, so the kernel works also for half functions with fixed external components. It projects out nonsinglets. For ordinary source insertions, an order permutation of odd factors on disjoint regions can change a sign, immaterial in (2). Use the AP signed change of variables to put the spin seam at the desired exit of each cut. On any fixed support these changes give just signed spin matrices on external components. The tests can be polarized or split into homogeneous parities. For a mixture use the direct sum of the two parity forms. We will only need (2) on homogeneous products.

Here are the additional markings allowed in that inequality.

* Inside a region one can replace a gauge plaquette factor or a scalar hopping factor by a bounded or polynomially bounded function of its actual arguments, and replace onsite factors by polynomials times their integrable boson weight. Mark these replacements in the product **before** integration. On the doubled side use reflected weights in the other half. There is no division by $W$ where it is zero. Operators on local spin slots can be inserted with the onsite factors in the corresponding order. The whole polynomial including these operations has a reflected conjugate as in Positivity. For unsummed marks first do the site contractions of [Heat action (6)](heat_action.md), retaining the contractions with the local interaction.
* Between factors of the heat evolution allow a fixed ordered list of local even Fock operators, with the intervening heat durations nonnegative and summing to the original one on the unit time interval of [Row transfer](heat_transfer.md). For example take $d\Gamma(\partial(uH))$ from a variation on one link. Its row support is in the two endpoints and the link, and its norm is bounded by the trace norm of the one-particle operator, bounded independently of volume. The same holds for repeated derivatives of a hop. Time choices here are fractions of the auxiliary heat time. They need not be ordered according to the physical coordinate used for reflection. At a cut not meeting the reads, split the layer calculation at all the specified heat times. The inserted operators are interior operators on their respective halves. Reflect them by the multiplicative antilinear rule of Plane, before taking the filled expectation. This gives the same positive pairing of the two lists, ordered independently in each half. Coincident times use the stated order inside each list and even factors on disjoint halves commute. This also follows by the absolutely convergent expansion in crossing events in Row transfer section 2. For a reflected local operator use its conjugate in the corresponding finite local CAR algebra, which preserves support and norm. The signs at the subsequent seam changes are again local conjugations. All estimates are uniform in the prescribed times.

When copying, record an entire collection of adjacent replacements or operations inside the same object. Distinct copies have disjoint sets of affected variables in the replicated direction. No new products of derivatives on a single slot are created by the doubling across a permitted cut. The estimate of Positivity section 4 applies with the enlarged local polynomial and norm constants. In particular the intervening heat factors together still cost at most $\exp(C\mathcal V)$, since the lengths sum to one. An inserted bounded factor costs its own norm once. The scalar and gauge bounds after absolute integration are extensive, and the lower bound in Positivity (2) absorbs the denominator in a new $C^\mathcal V$. This proves (3) for each fixed family of marks at **arbitrary separations**. Operators from independent local polynomial observables that happen to overlap can just be kept as a single local product on that cluster. Only the total original multiplicity at a site enters the enlarged norm and moment constants. At a cluster touching another through a local read, include the enlarged read before making the reflections.

We will also use (3) with a **single arbitrary test** $b$ of all the bosonic variables in $B$, with the other marks in a fixed enlargement. Put
$$
         I_d(b)=\int |b|\prod_{x\in B}(1+\|\phi_x\|)^d
                                     e^{-V_s(\phi_x)}\,d\mu_B .
$$
Normalize the test by $I_d(b)$ when positive, choosing $d$ larger than the fixed scalar powers in the other marks. In the absolute integral at the end of the reflections, each disjoint copy of $B$ now costs at most one for this integration, with the same enlarged constants on the remaining sites. Reflected link orientations and changes of coordinates preserve the reference measure. Thus the estimate with the test restored is
$$
                       |E(b)|\le C_{B,\text{marks}} I_d(b) .          \tag{5}
$$
It holds first for bounded measurable tests of bounded scalar support and hence for all tests of finite indicated norm. For this application the whole box plus its marked halo forms one initial object, without any assumption that $b$ factors into separate site tests.

## 4. Derivatives, compactness and time translations

For a local monomial compute its marginal at fixed arguments in $B$ by integrating the remaining variables of the original finite system. Differentiate this density before testing it, always in local invariant frames for group variables. The derivatives on gauge plaquettes are bounded and remain on the adjacent plaquettes. Those on the scalar kinetic exponent are polynomials times its original Gaussian hopping factor, with support in the neighboring rows. Those on $e^{-V_s}$ and onsite spin polynomials have the growth allowed above. The remaining derivative is on the heat evolution, where one uses
$$
   \partial e^{d\Gamma(uH)}
       =\int_0^1 e^{s d\Gamma(uH)}
                   d\Gamma(\partial(uH)) e^{(1-s)d\Gamma(uH)}\,ds .  \tag{6}
$$
Higher derivatives give finite sums of simplex integrals of the marked local operators of section 3, including the hits on a previous differentiated hop. Every additional physical read is in the fixed neighboring halo. In this formula the gauge dependence of the full heavy factor **and** of the four-dimensional kernel has been differentiated together. Separating the two by a propagator formula in a singular interacting ensemble would not give this localization. For the reflected computation there is no derivative of a moving cut. All the marked factors and their reads stay inside their assigned object.

At finite volume these differentiations under the other integrations follow by compactness of the links and the scalar moment assumptions. Scalar arguments on any prescribed compact set have bounded coefficients with integrable majorants. The denominator of the normalized marginal is constant in the held arguments. Apply (5) to each term, with its constants uniform in the auxiliary times. This proves (1) by $L^1$ duality, first almost everywhere, then everywhere by continuity. Ordered derivatives in group frames also bound the corresponding ordinary derivatives on a finite cover of charts. The same argument applies with any fixed finite family of extra local markings from section 3.

On fixed compact scalar sets (1) in the next derivative gives equicontinuity. Pass to a diagonal subsequence by the compactness theorem for equibounded equicontinuous families, using countably many boxes and derivatives, and then use the integrable majorant in (1) for the tails. This proves the total variation and derivative convergence stated in section 1. For additional heat marks one may take all rational times and fixed finite algebra bases on the countable supports. On a simplex of a prescribed order differentiation in one time inserts the commutator of its local operator with $d\Gamma(uH)$. Only neighboring generator terms meet it, by the CAR and even parity of the generator. It is another uniformly bounded local operator with a fixed enlargement of the support. The same bounds therefore give equicontinuity also in these times, up to each ordered face with its prescribed order, and pass (6) to the limit.

The resulting marginals are consistent, including all contractions with onsite auxiliary vertices. Normalization, translations in the signed frame, finite gauge changes and reflection positivity pass on finite tests. On a fixed finite collection of translates the bounds of section 3 are independent of all their positions, hence give tempered lattice distributions by absolute summation against rapidly decreasing tests. These are conclusions for local functionals; no positivity of all ordinary scalar marginal densities is inferred.

On the Hilbert quotient of the open positive-time algebra by the zero norm of its reflected form, let $S$ denote the shift one row farther into positive time. For any finite word combination $A$, put $b_j=\|[S^j A]\|^2$. These numbers are bounded independently of $j$ by (3) applied to two translated copies. By translation symmetry and reflection,
$$
        b_j=\langle[S^{j-1} A],[S^{j+1} A]\rangle,\quad
        b_j^2\le b_{j-1}b_{j+1}\qquad(j\ge1).
$$
The formula applies already in the positive semidefinite form. Thus $b_1\le b_0$, since an initial increase from a positive value would iterate geometrically, and $b_0=0$ forces $b_1=0$. The shift descends as a contraction. It is symmetric by the same translation identity and therefore extends to a self-adjoint contraction. Spatial translations and their inverses act unitarily. The two-row transfer is positive. One can take its negative logarithm on the complement of its kernel. This statement neither asserts positivity of the one-row spectrum nor reconstructs continuous spacetime symmetries.

The local nontriviality of this limit can be tested by the [scalar states](heat_scalars.md) below. [The geometry checks](check_heat_local.py) use even circles that do not admit a tiling by the chosen objects.
