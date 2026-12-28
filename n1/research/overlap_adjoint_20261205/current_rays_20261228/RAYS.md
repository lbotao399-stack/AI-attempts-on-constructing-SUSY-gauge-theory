# An all-degree derivative bound by independent current rays

Use the [first differential](README.md) in the Taylor coefficient basis. It does not use any axis injectivity, horizontal calculation or higher perturbation. At odd count $r$ let $c(r)$ be the sum of the orders of the $r$ smallest distinct positive jets in two variables. The list starts
$$
                   1,1,2,2,2,3,3,3,3,4,4,4,4,4,5,\ldots .
$$
We prove the unrestricted bound
$$
                      H_h^r(\delta;j)=0\qquad (j<c(r)).           \tag{Y1}
$$
Here $h$ counts even color jets and $j$ is total derivative order. The same bound applies to every derivative spin. We also give a sharper color-sensitive upper bound at any fixed pair of derivative counts. The proof uses finite filtrations in each such pair.

## 1. One positive current ray

Use Taylor **coefficients** in place of derivative components by dividing each multi-index jet by its factorial. On one ray, the positive odd jets have differential
$$
    d c_n^a=\tfrac12\sum_{i=1}^{n-1}\epsilon_{abc} c_i^b c_{n-i}^c,
            \qquad n\ge1 .
$$
The three color coordinates use an orthonormal basis. Declare the ordered exterior monomials orthonormal. Let $E$ count the sum of the positive indices and let $L_a$ act by the infinitesimal color rotation matrices, simultaneously on all generators. Put $C=-\sum_a L_a^2$, so its eigenvalue in spin $s$ is $s(s+1)$. Then
$$
                         dd^*+d^*d=E-C/2 .                        \tag{Y2}
$$
Here $d^*$ merges odd pairs using the same alternating color tensor.

For a direct verification, $d$ is a derivation and $d^*$ is of exterior differential-operator order two, so their graded commutator is of order at most two. Equivalently after expanding on an ordered product all terms with disjoint split and merger cancel, leaving contributions attached to one or two initial factors. Both sides kill the unit. On a generator the left side gives $(n-1)c_n^a$, since summing over complementary colors removes the factor two in the denominator. On $c_i^a c_j^b$ subtract the two individual contributions. Merging first then splitting gives
$$
                       \sum_{k=1}^{i+j-1} c_k^a c_{i+j-k}^b .
$$
Splitting one factor then merging with the other gives
$$
       -\sum_{1\le k<i+j,\ k\ne j}
           \left(c_k^a c_{i+j-k}^b
                       -\delta_{ab}\sum_t c_k^t c_{i+j-k}^t\right).
$$
Indeed splitting the first gives $k>j$, the second $k<j$, by the two-index contraction of alternating tensors. The trace summed over all $k$ vanishes by exterior antisymmetry. The result is
$$
                 \delta_{ab}\sum_t c_i^t c_j^t-c_i^b c_j^a
                      =\sum_t (L_t c_i^a)(L_t c_j^b),
$$
which is exactly the cross term of $-C/2$. This proves (Y2).

On every finite energy piece the harmonic subspace gives the cohomology by orthogonal decomposition. In spin $s$ a harmonic vector must have energy $s(s+1)/2$. Any highest weight monomial contributing to such a vector needs at least $s$ factors of color weight $+1$, in the spin-one basis of weights $+1,0,-1$. Their positive indices are distinct. They already cost at least that much, with equality only for indices $1,\ldots,s$ and no further letters. This monomial is a highest vector and harmonic by (Y2). Thus at odd count $s$ the cohomology is one spin-$s$ representation $V_s$ at energy $s(s+1)/2$, with no other contributions. This includes the empty wedge.

## 2. A convex filtration in two derivative directions

Represent each positive derivative index uniquely as $nP$, with $P=(a,b)$ a primitive nonnegative lattice pair and $n\ge1$. Assign to the odd variable of index $A$ the Euclidean norm $\|A\|_2$ as a filtration weight. Give every even variable weight zero. Sum the weights over a monomial. The differential never decreases this sum by the triangle inequality, and every term varying an even jet strictly increases it. At fixed derivative pair, counts and bounded odd degree the list of weights is finite. Equal weight in an odd split occurs exactly when both summands are positive multiples of the same primitive pair. The differential preserving the filtration weight is therefore the tensor product differential on the separate positive current rays with the even variables as spectators. The assigned weights commute with color rotations and with the two derivative counts.

Compute this first cohomology by §1. A ray occupied at odd count $s_P$ contributes spin $s_P$ at derivative pair $P s_P(s_P+1)/2$. The cost in total derivative order is exactly that of the distinct jets
$$
                       P,2P,\ldots,s_P P .
$$
Different rays contribute disjoint lists. This proves (Y1) by the finite filtration, even before color invariants. Taking color invariants is exact on the finite graded pieces. The new estimate uses the full derivative cost of distinct scalar jets with no sign or restriction hypothesis on the scalar axis.

For a precise color bound, set $V_s(z)=\sum_{i=-s}^s z^i$ in character notation. Form
$$
 \prod_{P=(a,b)\ \mathrm{primitive}}
    \left(\sum_{s\ge0} w^s (X^a Y^b)^{s(s+1)/2} V_s(z)\right)
  \prod_{a,b\ge0}\prod_{i=-1}^1(1-u X^aY^b z^i)^{-1}.            \tag{Y3}
$$
Read the coefficient of $w^r u^h X^{j_x} Y^{j_y}$, taking color weight zero minus color weight one. This bounds the full invariant cohomology in that derivative pair. To bound derivative singlets it is valid to keep the central pair $j_x=j_y$. No difference of adjacent derivative-weight bounds is justified, since the radial filtration does not preserve the full derivative rotation group.

## 3. Application at the two indices

In the notation of [First (1)](../reduced_differential_20261228/First.md), $j=N-2h$. The costs are $c(10)=24$ and $c(14)=40$. Thus the entire $(N,r)=(32,14)$ first comparison vanishes, and at $(28,10)$ only $h=0,1,2$ survive this bound. In the physical comparison these are upper-bound spaces, without a physical splitting by $h$. The incoming and outgoing first ranks at all excluded counts exhaust their dimensions by ordinary rank-nullity and (Y1).

The exact central counts from (Y3) for the remaining three values of $h$ are given below at three successive odd counts. The neighboring pair is included as a separate check only.

| $h$ | Central $r=9,10,11$ | Neighboring $r=9,10,11$ |
|---:|---:|---:|
|0|14288, 2247, 58|13968, 2267, 41|
|1|30340, 1485, 0|27965, 1325, 0|
|2|14171, 46, 0|12972, 90, 0|

The standalone [character check](ray_count.py) and [receipt](ray_count.txt) reproduce these numbers and the vanishing controls. The bound at odd count ten before any further differential is therefore 3778 summed over all three even counts. The actual scalar image may be smaller.
