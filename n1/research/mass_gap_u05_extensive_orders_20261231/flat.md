# A quantitative flat estimate

Use the Hilbert space of all sites, spin and adjoint color. Write
$F(R)=\operatorname{Re}\operatorname{tr}(R^\dagger R)$ for the
squared Frobenius norm and $\|\cdot\|$ for the operator norm.
The starting point is a finite identity on an even box with the
actual seam sign.

## Half a cycle

If $T$ is one flat shift, then $TT^\dagger=1$ and $T^n=-1$.
Write $n=2k$. The matrix
$A=-\sum_{j=0}^{k-1}(T^2)^j T$ satisfies

$$
 A(T-T^\dagger)/2 = (1-(T^2)^k)/2=1,\qquad \|A\|\le k .
$$

[`undo_diff`](HalfCycle.lean) proves the identity without needing
an eigenbasis. For a periodic shift the numerator would vanish.
The [flat Gram identity](Gram.lean) expresses $F(KR)$ for the
kinetic operator as the sum of the four squared difference norms
on $R$. Using just one direction and relaxing $k\le n$ gives
$F(R)\le n^2 F(KR)$.

## From kinetic to overlap

At the identity configuration put $Z=1-H^2/256$ and
$B=\sum_{r\ge0} \binom{2r}r 4^{-r} Z^r$. Here $H$ is the
Hermitian Wilson kernel. The series satisfies $B^2(1-Z)=1$.
The [contractive left inverse](InverseBinomial.lean) $B(1-Z)$
has squared norm $\|1-Z\|\le1$. Hence $F(R)\le F(BR)$.

For the flat overlap $D_0$, [`flat_skew`](FlatSkew.lean) gives
$KB=16(D_0-D_0^\dagger)$. This step uses flat commutation.
Normality gives $F(D_0^\dagger R)=F(D_0R)$. Combining the three
inequalities proves [`flat_lower`](FlatLower.lean)

$$
 F(R)\le F(BR)\le n^2 F(KBR)
      \le (32n)^2 F(D_0 R).
$$

The argument works for every test matrix, so it carries over to
[perturbations](links.md) and then to single columns. It makes no
claim of a uniform flat gap as $n$ grows. The
[momentum check](check_flat.py) includes the two-site box and
tracks the product of the smallest singular value with $n$.
