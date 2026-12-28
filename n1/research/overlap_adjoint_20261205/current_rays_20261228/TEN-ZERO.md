# Ten ordinary currents at derivative order 28

This is the algebraic part of the exclusion. Work in characteristic zero. Use the positive Taylor coefficients of an odd adjoint-valued series $c$ in two variables, with differential $\delta c=[c,c]/2$. Take color invariants. Total derivative pair refers to the two exponents in the Taylor series, summed over all letters. There are no even letters in this paper.

**Theorem.** In derivative pair $(14,14)$ the cohomology in length ten has dimension exactly 218 and the cohomology in length eleven is zero. In **all** derivative pairs of total order 28 the length-ten cohomology is spanned by products of five jets of
$$
                         S=\partial_x c\cdot\partial_y c
$$
and length-eleven cohomology vanishes. Here a jet of $S$ is a Taylor coefficient of this series, equivalently an ordinary derivative divided by its factorial. Each product used in length ten has total extra order eighteen and contains a positive derivative of $S$.

We use the one-ray Laplacian in [Rays](RAYS.md) §1 and the finite perturbation identity in [Neighbors](NEIGHBORS.md) §1. The two estimates below apply to dual finite-dimensional spaces. Their coincidence determines the rational dimensions. In particular the assertion does not require a comparison between two nullities computed in different characteristics.

## 1. A lower bound on cohomology

The Taylor coefficients of $S$ are closed. Indeed $\delta(\partial_i c)=[c,\partial_i c]$ in formal series, and the graded derivation rule gives simultaneous adjoint invariance of the contraction. Restricting all color vectors to the same unit color direction kills every boundary, since its bracket vanishes.

Write the scalar odd coefficient of index $(a,b)\ne(0,0)$ on that axis as $z_{ab}$. In the central pair there are 358 monomials in ten distinct $z$'s. Enumerate unordered subsets by increasing total order, breaking ties by index. For five pairs of nonzero integers $(u_i,v_i)$ take the central pair of
$$
                \prod_{i=1}^{5} u_i v_i S(u_i,v_i).
$$
This evaluation uses only the finitely many Taylor coefficients relevant to that pair. On a monomial of ten prescribed indices its restriction is the determinant with those ten rows, and with the two entries for point $i$ in row $(a,b)$ given by
$$
                         (a u_i^a v_i^b,\ b u_i^a v_i^b).          \tag{C1}
$$
This follows by expanding a product of ten odd linear forms. A common choice of row orientation suffices.

The [determinant check](ray_axis_cert.py) gives 218 independent columns of this matrix over each of the primes 1009 and 1013. It enumerates all monomials without doing linear algebra on the original color complex. A nonzero minor for either list of integral evaluation points gives 218 independent rational restrictions and thus 218 independent cohomology classes. The two lists need not be identical. This is a lower bound only. It requires no injectivity hypothesis on restriction. A second implementation using individual determinants is discussed in [Checks](Checks.md).

## 2. A contraction suited to the upper bound

The dual complex is the exterior chain complex of
$\mathfrak{sl}_2\otimes(x,y)\mathbb C[x,y]$, in fixed derivative pair. The dual boundary merges two currents and adds their indices. Its part $d_0$ on individual rays has one harmonic spin $s$ in occupancy $s$ and ray energy $T_s=s(s+1)/2$ by Rays. A configuration consists of primitive rays $R$ with positive occupations $s_R$, where $\sum T_{s_R}R=(14,14)$ and $\sum s_R$ is the length. Its color space is the tensor product of spins $s_R$. Use just its invariants. The exact enumeration is

| length | configurations | invariant dimension |
|---:|---:|---:|
|9|489|14288|
|10|83|2247|
|11|2|58|

The middle and last dimensions in this table are the domain dimensions used below. Enumeration groups primitive rays by total order and uses the smallest costs of remaining distinct multiples for pruning as in [Ten plus one](TEN-ONE.md) §2. The dimension of each color invariant space is obtained by the elementary spin coupling rule in that section.

Write $I_R,P_R$ for harmonic inclusion and projection on a ray. Let $a_R$ be its adjoint boundary followed by the inverse Laplacian, zero on harmonics. Use this particular contraction of the tensor product,
$$
  a=\sum_R \left(\prod_{T\prec R} I_TP_T\right)a_R,\qquad
  I=\bigotimes I_R,\qquad P=\bigotimes P_R,                        \tag{C2}
$$
with priorities by increasing $(|R|,R_x,R_y)$. The odd operator $a_R$ includes its exterior sign in the order in which the letters are actually written. The projections are even. The identity $d_0 a+a d_0=1-IP$ follows by telescoping in priority order and $Pa=aI=0$. This choice permits exact computation with untouched tensor factors omitted. The proof of (Z2) applies unchanged, giving
$$
                      D=P b(1+a b)^{-1} I,                         \tag{C3}
$$
where $b$ consists of the mergers between distinct rays. Counts and the two total exponents are finite here. Each such merger strictly lowers the sum of $a_x^2/(a_x+a_y)$ over positive indices $(a_x,a_y)$, by strict convexity of the square in the normalized first coordinate. The homotopy preserves it. Multiplication by $\operatorname{lcm}(1,\dots,28)$ makes this a nonnegative integer weight. This proves finiteness of (C3) and supplies an exact order for its evaluation. Color invariants commute with this calculation by equivariance and complete reducibility.

## 3. Elementary matrices used in the calculation

Here we spell out the normalization, including exterior signs. Use an orthonormal compact real basis $e_i$ with $[e_i,e_j]=\epsilon_{ijk} e_k$. In its complexification take
$$
   X_0=e_1-i e_2,\qquad X_1=i e_3,\qquad X_2=e_1+i e_2 .
$$
Then $[X_u,X_v]=(v-u)X_{u+v-1}$ for unequal indices and the Hermitian squared norms are $2/\binom2u$. The tensor-product action uses $E X_u=(2-u)X_{u+1}$, $F X_u=uX_{u-1}$, $H X_u=(u-1)X_u$. Thus $C/2=(F E+H(H+1))/2$ in these weight units. On a ray of energy $e$ and length $s$, the pseudoinverse of the Laplacian is the polynomial in $C/2$ that takes value $(e-T_j)^{-1}$ at $T_j$ if $e\ne T_j$, and zero otherwise, for $0\le j\le s$. The program implements it by Lagrange interpolation and checks the identity $L L^+ L=L$.

When the ray indices are precisely $1,\ldots,s$ times its primitive direction, number the basis of spin $s$ by $U=0,\ldots,2s$. The harmonic projection sends a tensor of color indices $u_1,\ldots,u_s$ to $U=\sum_i u_i$. Inclusion sends $U$ to these tensors with coefficients
$$
                   \frac{\prod_i\binom2{u_i}}{\binom{2s}U}.
$$
Indeed these are multiplication of binary forms and its polarization, normalized to compose to the identity by the binomial formula. The projector is the unique equivariant projection to the maximal spin. Other index lists have zero harmonic projection by Rays. These formulas also verify the inclusion directly in the Hermitian basis.

For a merger bring the two selected letters to the front, apply the bracket in their order, and sort the resulting list back to increasing angle and increasing multiple within each ray, multiplying both exterior permutation signs. For a ray split of an index $n$ into $j,n-j$ with $j\le n-j$, the coefficient of ordered colors $u,v$ on splitting color $u+v-1$ is
$$
          \frac{(v-u)\binom2u\binom2v}
          {2\binom2{u+v-1}(1+\mathbf1_{2j=n})}.                   \tag{C4}
$$
For distinct multiples this is the adjoint coefficient from the three norms. For equal multiples both ordered color pairs appear, so each is halved. Splitting the letter with $i$ preceding letters contributes $(-1)^i$ and the final permutation sign. In (C2) first apply the prior ray projections, then the local inverse Laplacian, then this split. All of these calculations may use redundant ordered color tensors for repeated indices. They descend to the exterior quotient, since the total color action preserves the alternating relations and the boundary and adjoint split are the ordinary exterior operations. A word with more than three equal indices vanishes outright.

The invariant basis uses the noncrossing brackets of Ten plus one §2. For an output configuration it suffices to read the coefficients of the monomials indexed by the counts of closings in that basis. The leading exponents are distinct, so this is an invertible triangular coordinate change. Even arbitrary output coefficient probes could be used for a lower rank. Signs for moving spectator factors are described next.

## 4. Exact submatrices without large ambient tensors

For a direction $L$, each merger decreases weakly the sum of $|\det(L,A)|$ over its current indices $A$, and (C2) preserves it. The difference of this sum between an input and output configuration is called the loss for that pair. A negative loss at any direction certifies a zero matrix block. Testing the rays of both configurations suffices, since the loss is linear in $L$ in the sectors between them and vanishes beyond the extreme directions by equality of the total index.

In each open sector between consecutive listed rays, the loss is either positive throughout or identically zero when the comparison passes. Test it at the sum of the two primitive endpoints. A listed ray is active if it adjoins some positive sector. Any spectator ray outside this set must stay untouched. Indeed a merger touching it as input strictly decreases the hinge immediately to its side toward the other input. A merger producing it strictly decreases the hinge at the ray itself. Neither is possible for a spectator. The tensor on an untouched ray is harmonic, so its local homotopy vanishes and its harmonic projector acts as the identity. Thus a block of (C3) is computed on the active factors alone with the same priorities, tensoring by the identity on the others. The sign is the product of the input and output signs that move all active rays to the front. An interchange of occupancies $s,t$ contributes $(-1)^{st}$.

For an exact block the program expands (C3) in this smaller space. It first lists the allowed words of indices that can reach the output, testing hinge inequalities at each stage. All nonzero contributions are included. A terminal merger must give the precise harmonic output index list. Once reached, a further nonray merger would strictly lower the integer weight of §2. All nonterminal paths use a minus sign for each homotopy followed in the expansion. Accumulating by strictly decreasing integer weight therefore gives exactly the requested block. Intermediate splitting can introduce repeated indices and additional rays. Neither is forbidden.

## 5. Rank certificates with unknown initial columns

Fix the block order of configurations given in `allrows` of the [standalone program](ray_certificate.py). The program checks it is a permutation. For each output configuration, among inputs passing the hinge test, choose a cutoff immediately after the **last** block with more than five active letters in its input. Use zero if no such block occurs. The row is then known exactly from the cutoff onward. Its earlier entries are left arbitrary. A row with no eligible block in that suffix may be discarded.

Process the rows in nondecreasing cutoff order. For each, eliminate the largest known nonzero coordinate using an earlier pivot there if available. The earlier row is known on the entire suffix currently used. When a new pivot is found, normalize the row and retain its known suffix. Each retained row is the known part of a genuine linear combination of whole rows. Its largest nonzero position in the *whole* row is exactly the recorded pivot, since every unknown position is smaller. All pivot positions are distinct. The retained whole rows are therefore independent for every completion, by triangularity. In particular no zero assumption on an uncomputed entry is involved.

The ranks obtained at both primes are

| input length | exact blocks evaluated | coefficient rows read | domain | rank lower bound |
|---:|---:|---:|---:|---:|
|11|20|376|58|58|
|10|1231|10451|2247|1971|

All arrays representing local operators use signed 64-bit integers with modular reduction. At most five active letters are used, so a local contracted index has dimension at most $3^5=243$. Reduced entries are at most 1012. In the inverse Laplacian test the diagonal energy and triangular shifts are bounded by 28, and even the unreduced three-factor matrix product is bounded per entry by $243^2\cdot1041^3<2^{63}$. Other local products have at most two factors before reduction, and accumulations into the word arrays are reduced on each addition. The invariant bracket coefficients are expanded with ordinary integer arithmetic before conversion. There are at most eleven bracket factors, so the absolute coefficients before reduction are at most $2^{11}$. The angle ordering uses the integer part of $10000 A_y/|A|$ and is exact since distinct fractions here differ by at least $1/28^2$.

All denominators in the chosen formulas are units at the primes. In particular the interpolation differences are nonzero differences of triangular numbers with indices at most five, and all energy differences inverted are nonzero integers of magnitude at most 28. The polarization denominators have prime divisors at most ten. Thus the modular ranks of these known parts are lower bounds in characteristic zero. One can also apply the argument directly to the full rational transfer on length at most eleven, since the additional triangular indices and factorial arguments there are still well below either prime.

## 6. Closing the comparison

At length eleven the transferred boundary is injective on the entire central color invariant space. At length ten the cohomology has dimension at most
$$
                         2247-1971-58=218 .                       \tag{C5}
$$
Here the two subtractions concern outgoing and incoming ranks of the dual chain complex. The comparison (C3) and finite duality give the same dimension for cohomology. Section 1 supplies equality and spanning by the five-factor products. Those products have a derivative-rotation invariant span in all pairs of the given total order. Cohomology modulo their span is a finite-dimensional module of even total order for the derivative $SL_2$, so every irreducible has central weight. Its central weight has just been shown zero. This proves the theorem, including the all-pairs assertion in length eleven by the same argument without products.

See [Character](Character.md) for the complete derivative multiplicities and [Exterior](Exterior.md) for an independent rank argument.
