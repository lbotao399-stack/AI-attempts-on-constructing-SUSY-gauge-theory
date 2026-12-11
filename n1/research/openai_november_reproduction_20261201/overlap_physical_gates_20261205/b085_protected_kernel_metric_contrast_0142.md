# B08.5: protected kernel metric bounds the massive contrast

Dec 11 01:42 UTC. Actual native Hermitian overlap A=gamma5 D on a
locally constant nullity chart. No massive-only sector is deleted.
This separates its regularized physical contrast from the exact
graph metric of its protected kernel.

Assume dim ker A=r. In a fixed orthogonal decomposition of
dimensions r and n-r write A=[[B,C],[C*,H]], with actual H
invertible on this chart. Rank and the Schur formula give
B=C H^-1 C*. Write L=C H^-1, T=[L;I], and G=T*T=I+L*L.
Then A=T H T* exactly. Thus the nonzero spectrum of A equals
the spectrum of G^(1/2) H G^(1/2), since T G^-1/2 is an isometry.
The protected null frame is exactly
    [I;-L*](I+LL*)^-1/2.
In particular the actual null-source Gram uses this metric
factor as well as the original source entries.

For each sign separately, order the positive eigenvalues or the
absolute values of negative eigenvalues of H and of the
nonzero A spectrum in descending order. Call the matched values
h_j and a_j. Then a_j>=h_j>0, since G^(1/2) H G^(1/2) has the
generalized Rayleigh quotient <v,Hv>/<v,G^-1 v>. For the positive
j-th eigenvalue, optimize over j-dimensional spaces on which
H's usual minimum Rayleigh quotient is positive. On each such
space G^-1<=I improves the quotient. Apply the same argument
to -H for the other sign. Also
    sum_j log(a_j/h_j)=log det G=log det(I+LL*).
No ordering assumption across the two signs is needed.

Take genuine physical masses 0<=m_0<m_1<1. For x>0 set
    f(x)=(1/4) log[(m_0²+(1-m_0²)x²)/(m_1²+(1-m_1²)x²)].
This uses A²=D*D and the exact physical GW mass normalization.
One has 0<=d f/d log x<=1/2: the derivative is half the
difference of the two fractional x² weights; it is increasing
as the mass is lowered at fixed x. Consequently

    0 <= sum_j[f(a_j)-f(h_j)] <= (1/2) log det(I+LL*).

This bound is uniform in the physical masses (including zero in
the nonzero-spectrum term) and is at most (r/2) log(1+||L||²).
For the full regulated contrast include r/4 log(m_0²/m_1²)
when m_0>0. When m_0 decreases to zero, that protected divergence
is a constant on the chosen nullity chart and can be removed
only when the actual signed test kills constants, or kept
explicitly otherwise. This is not a claim that the original
massless partition weights this sector like the massive one.

The lower bound is sharp when the source-free graph is trivial,
and the graph metric need not be small even at low r. This
reduces the nonzero mass contrast to an actual complementary
hard log plus a nonnegative metric with a quantitative rank
budget; no low physical inverse from the null space enters.
The actual law still needs a bound on that graph/metric,
actual complement and original marks. Fixed-rank algebra alone
does not establish ambient prevalence or a score.
