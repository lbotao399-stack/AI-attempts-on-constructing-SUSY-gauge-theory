# Low-mode signed Pfaffian: verified orientation and crossing parity

**Scope.** Pointwise readout on one frozen compact thermal field. The original real oriented Majorana Pfaffian and reduced parallel-mode convention are unchanged. This establishes a certificate format, not a probability estimate or an actual ensemble measurement.

## Exact orientation extraction

Fix the negative-mass parameter $\lambda=-m\in[0,\delta]$. Remove the exact common-shift fixed subspace: its Pfaffian factor has even degree at $\lambda=0$ and does not change sign. Take a **single fixed** real orthonormal site-color basis splitting the reduced spectral subspaces of $K$ below and above a cut $\eta>\delta$, each with all four spin coordinates. This basis does not change with $\lambda$. Write the skew Majorana matrix in that order,
$$
 M_\lambda=\begin{pmatrix}L_\lambda & B_\lambda\\ -B_\lambda^{T} & H_\lambda\end{pmatrix}.
$$
Use transpose, not adjoint, in the algebraic skew identity (the skew matrices can be evaluated in the convention realizing the physical real sign). Coercivity of the high **Wilson** block guarantees invertibility of the corresponding high **skew** block $H_\lambda$ everywhere in this interval. Then
$$
 E_\lambda=L_\lambda+B_\lambda H_\lambda^{-1}B_\lambda^{T},
 \qquad
 \operatorname{Pf}M_\lambda=\operatorname{Pf}E_\lambda\,\operatorname{Pf}H_\lambda.
$$
This follows by the lower unit-triangular congruence with top-right block zero and lower-left block $H_\lambda^{-1}B_\lambda^T$, whose determinant is one. The congruence explicitly diagonalizes $M_\lambda$ into $E_\lambda,H_\lambda$. In the real Pfaffian convention the nonvanishing high factor has constant sign. Alternatively, one may take a fixed Majorana-real basis, or use the same fixed phase for the entire interval and track the real relative signs of the physical low factors. Changing the fixed basis multiplies the total Pfaffian by a fixed orientation factor, which cancels in the ratio. Never compare two low Pfaffians computed in separately oriented bases unless their change of basis is tracked.

After the even exact parallel factor is removed, the original positive-side calibration fixes positive sign at the mass-zero reference, which is nonsingular on the reduced space. Therefore for nonzero endpoint Pfaffians, the sign of the physical endpoint is exactly the sign of the real low-Pfaffian endpoint ratio. Opposite endpoint signs certify odd net parity; equal signs certify even parity, **not absence of roots**. If the endpoint Pfaffian is zero, classify separately as zero. A determinant endpoint is merely a square and cannot supply this parity.

## Inputs for a verifiable readout on an actual field

1. Freeze the original links, spin signs, charge-conjugation convention, mass and transfer geometry. Require exact/algebraic coefficients or outward enclosures tied to those exact data, not just reinterpreted floating values. Certify any removed parallel space exactly; do not drop merely small modes.
2. Pin the reduced orthonormal basis orientation or a fixed transformation with certified determinant sign, and the low/high split with certified Hermitian $K$ cut separation. Keep all spin coordinates in each low/high projector. Certify the high lower gap on the whole interval (e.g. $\eta-\delta>0$) and verify skew transpose structure and inherited Pfaffian reality convention.
3. For **net parity**, bound each low endpoint Pfaffian by a signed interval excluding zero, with certified high inverse and low Schur-entry errors. One may multiply endpoint signs instead of dividing. This is enough for parity and does not require a spectral-flow slope assumption. In the complex skew convention and without separately fixed low/high phases, use the pinned real ratio of the full signed values or explicitly carry the high phase; do not infer a complex number's sign from its magnitude.
4. For a complete **root count**, if coefficients are exact rationals (or real algebraic with exact isolation), interpolate or expand the polynomial Pfaffian numerator, using for instance $\operatorname{Pf}(E)=\operatorname{Pf}(M)/\operatorname{Pf}(H)$ and the proved nonvanishing denominator. Verify polynomial identity, perform square-free decomposition, and isolate each distinct root by a Sturm sequence, retaining multiplicity parity. One can also use interval root-free covers plus validated simple-root sign/slope brackets, with separate proof for any tangencies or degeneracies. An uncompensated grid test or ordinary floating eigenvalue tracking does not control repeated roots.
5. To classify a field-independent probability later, retain the individual **signed** endpoint labels and absolute-Pfaffian masses (or a rigorous enclosure of the unclassified mass). A count of accepted fields or a signed thermal expectation does not supply the weighted parity probability.

## Exact stress example: two simple crossings and a doubled one

Use $J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$ and $\lambda\in[0,1]$. The high block is $(2+\lambda)J$, strictly positive oriented. The low block consists of four skew pairs with coefficients $25/36-\lambda$, $1/2-\lambda$, $1/2-\lambda$, $3/4-\lambda$, and $B$ is identity from the first pair to the high pair, zero otherwise. The exact first effective coefficient is
$$
 f(\lambda)=25/36-\lambda-\frac1{2+\lambda}
 =\frac{(1/4-\lambda)(\lambda+14/9)}{2+\lambda}.
$$
It is strictly decreasing on the interval and has its only zero at $1/4$. The full Pfaffian thus has odd roots at $1/4$ and $3/4$ and an even double zero at $1/2$. Relative sign at endpoints is even. Here endpoint-only parity is correct, but a two-endpoint no-crossing claim would be false; the double zero is invisible to orientation signs. This synthetic real skew pencil is an algebraic test, not a Wilson field.

~~~python
from fractions import Fraction as F
from functools import lru_cache

def pf(A):
    @lru_cache(None)
    def go(ids):
        if not ids:
            return F(1)
        i = ids[0]
        return sum((-1)**(j+1)*A[i][ids[j]]*go(ids[1:j]+ids[j+1:])
                   for j in range(1,len(ids)))
    return go(tuple(range(len(A))))

def fixture(t):
    H = 2+t
    a = F(25,36)-t
    A = [[F(0) for _ in range(10)] for _ in range(10)]
    def skew(i,j,z):
        A[i][j],A[j][i] = z,-z
    for i,z in enumerate([a,F(1,2)-t,F(1,2)-t,F(3,4)-t,H]):
        skew(2*i,2*i+1,z)
    skew(0,8,F(1))
    skew(1,9,F(1))
    f = a-1/H
    assert f == (F(1,4)-t)*(t+F(14,9))/H
    expected = H*f*(F(1,2)-t)**2*(F(3,4)-t)
    assert pf(A)==expected
    A[0],A[1]=A[1],A[0]
    for row in A:
        row[0],row[1]=row[1],row[0]
    assert pf(A)==-expected
    return expected

pts = [F(0),F(1,4),F(1,3),F(1,2),F(2,3),F(3,4),F(1)]
signs = [int(z>0)-int(z<0) for z in map(fixture,pts)]
assert signs == [1,0,-1,0,-1,0,1]
print(signs, 'direct Pf, nonzero complement, and orientation reversal verified')
~~~
