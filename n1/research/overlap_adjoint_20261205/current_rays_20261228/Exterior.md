# A second upper certificate with the joint Laplacian

This is a separate AI calculation of the two transfer rank bounds in [Ten ordinary currents](TEN-ZERO.md), §§2–5. It shares the hinge inequalities, input configuration order, threshold five and known-suffix criterion. It changes the contraction, construction of the elementary matrices, signs, spin basis, row reduction and prime. The [program](wedge.py) uses Python integers and fractions without NumPy. Its [output](wedge.txt) gives ranks at least 58 and 1971 over characteristic zero. Agreement of checksums between the two constructions is neither used nor expected.

## 1. Configurations and exterior words

For a primitive nonnegative ray $R$, a harmonic spin $s$ contributes $(s,T_s R)$ in length and bidegree. List the ray choices by increasing $(|R|,R_y)$, with $|R|=R_x+R_y$, and then positive occupancies in increasing order. This assigns the same IDs as the ordering by second-coordinate fraction within fixed total degree. At a stage with $k$ letters left, prune if the least available primitive order times $k$ exceeds the remaining total. Also prune by the sum of the $k$ least costs of distinct positive multiples, allowing all available and previously used rays. Both are lower bounds. The counts in lengths $11,10,9$ are $2,83,489$ and the invariant dimensions are $58,2247,14288$. The prescribed permutation of input blocks is an optimization only. The proof works for any permutation with enough exhibited pivots.

Within each configuration the new exterior ordering is lexicographic on triples $(R,n,u)$, where $nR$ is the index and $u=0,1,2$ the binary exponent in the color basis of Ten ordinary currents §3. A repeated triple vanishes. The bracket coefficient on colors $u,v$ is $v-u$ at exponent $u+v-1$. With positions numbered from zero, bringing $i<j$ to the front gives sign $(-1)^{i+j-1}$. A further sign inserts the result into the sorted remainder. Thus even terms with repeated uncolored indices use the actual wedge.

## 2. Rational inversion

Write $d_0$ for the same-ray boundary, $b$ for the cross-ray boundary. The adjoint $d_0^*$ splits $n=a+b'$ into $a\le b'$ and requires $u<v$ for equal multiples. Its coefficient is
$$
 (v-u)\,\frac{g(u+v-1)}{g(u)g(v)},\qquad (g(0),g(1),g(2))=(2,1,2).
$$
It has the sign of the original slot followed by the sign of sorting. This is the transpose with the basis norms, with exactly one entry for each unordered split.

On a word of active colors form the joint Laplacian $L=d_0d_0^*+d_0^*d_0$ by both compositions. It preserves the uncolored indices and total exponent separately on each ray by [Rays](RAYS.md) (Y2). The program checks this support directly for each inverted block. The harmonic projector $\Pi$ vanishes unless the occupied multiples on every ray are the initial consecutive ones. In an eligible exponent block its entry from any word to a target word is the product over rays of
$$
              \frac{\prod_i\binom{2}{u_i}}{\binom{2s}{\sum_i u_i}},
$$
where the $u_i$ are the target exponents. This is the polarization of a binary form, since multiplication maps every monomial tensor in that block to the same monomial. It projects onto the unique top spin for each ray.

Use the joint homotopy
$$
               a=d_0^*(L+\Pi)^{-1}.
$$
The inverse exists since the orthogonal complement of harmonics has positive Laplacian, and the new summand is identity on its kernel. Consequently $d_0a+ad_0=1-\Pi$, $aI=Pa=0$ in [Neighbors](NEIGHBORS.md) §1. Harmonic spectators contribute zero to $d_0,d_0^*$ and $L$ and identity to their own projection. After moving all active factors to the front, the contraction on this subspace is exactly the joint contraction of the active factors tensored with identity. This proves the same removal rule, including the two exterior reorderings. Here the inverse is taken before any modular reduction. There are 4952 rational inversions with sizes at most 19, using the ray pattern and total exponents as cache keys. Every denominator reduced by the calculation is checked for invertibility by modular inversion.

For each target, start in an ordered wedge with at most five active letters. Apply $b$. Project immediately if the index list is the target. Any further transfer there would strictly decrease the convex weight. Otherwise discard any impossible hinge comparison, apply $-a$ and recurse. Each nonterminal step decreases the convex weight, so this computes precisely $P b(1+ab)^{-1}I$. In particular, the joint inverse can differ from the ordered telescoping homotopy used in the first certificate.

## 3. Invariants and rank

Construct inputs by coupling binary forms from left to right. Suppose the old binary degree is $h$ and the next is $d$. Choose $0\le c\le\min(h,d)$ and put $f=h+d-2c$. The inclusion of degree $f$ is polarization into degrees $h-c,d-c$, multiplied by $(X Y'-Y X')^c$. Its coefficient from exponent $t$ to exponents $i,j$ is zero unless $t=i+j-c$ belongs to $[0,f]$. Otherwise it equals
$$
    \binom ft^{-1}\sum_{k=0}^c(-1)^k
         \binom ck\binom{h-c}{i-k}\binom{d-c}{j-c+k}.
$$
Out-of-range binomials vanish. These nonzero equivariant inclusions have the Clebsch–Gordan degrees once each. Paths ending in degree zero form an invariant basis. On outputs it suffices to probe monomial exponents equal to path contraction counts. Even an incomplete set of probes could give a valid rank lower bound.

Use the known suffix of every output row. If an eligible block uses more than five active inputs, drop that block and the entire prefix through it. Compare the remaining rows in order of increasing prefix length, pivoting from the right. Unknown entries always lie strictly to the left of a retained pivot, including after reduction. Distinct pivots therefore certify independence of the whole rational rows by the same suffix elimination on the corresponding minor modulo 65521. This modular argument needs care if an uncomputed rational entry has a pole. For this calculation the full transfer is integral at the prime, as proved next. In the reduction of the full matrix the ignored prefix can therefore take arbitrary field values.

For clarity about these prefixes, on the entire length-$k$ space, $k\le11$, the eigenvalues of $L$ are sums $\sum_R(e_R-T_{j_R})$ of nonnegative integers, by (Y2). The sum of ray energies is at most 28. The projector and inverse are polynomials in $L$ obtained by interpolation at $0,\ldots,28$, with the inverse taking value one at zero. All differences and nonzero eigenvalues are units at 65521. The norms, polarizations and coupling degrees use only integers with prime factors smaller than this prime in their denominators. Thus even the unused rational entries are integral at the chosen prime. This justifies specialization for the actual matrix.

| input length | active sizes $2,3,4,5$ in blocks | rows used | pivots |
|---:|---|---:|---:|
|11|6, 2, 4, 8|376|58|
|10|136, 234, 494, 367|10451|1971|

The independent [integer lower bound](Character.md) now forces equality in the central cohomology comparison.
