# A diagonal estimate from the empty-word Ward identity

[VacuumRate](VacuumRate.lean) removes the separate vacuum growth
hypothesis from [WardInputs](WardAssembly.lean). Fix one Weyl component.
Conservation and the mixed test with both words empty and the two indices
equal suffice. Every admissible profile \(h\), even with a sign-changing
spatial cutoff, has a constant \(C\ge 0\) such that for every integer
\(R\ge 0\)
\[
  \operatorname{Re}\mathrm{mixedRegulated}_{\alpha\alpha}
  (h,h,\Omega,\Omega;R,R)\le C(R+1).
\]

## How the ordered limit controls the diagonal

An ordered limit alone gives no estimate along the diagonal of a
general double sequence. In this problem the real vacuum anticommutator
form \(B\) is positive semidefinite, translation invariant, and vanishes
on spacelike-separated real probes by graded locality.
[VacuumContact](VacuumContact.lean) proves these properties on the
Wightman domain. [VacuumContactLimit](VacuumContactLimit.lean)
identifies the form with the real mixed reading and gives the ordered
limit zero for the fixed canonical profile \(h^0\).

Take a smooth spatial partition with compact support and integer
translates summing to one. For \(r=R+1\),
[TileExpansion](TileExpansion.lean) gives the exact decomposition
\[
 h_R = \sum_{i\in I_R} \tau_i(c_i P + e_{R,i}),\qquad
 c_i=b(i/r),\qquad I_R=[-Lr,Lr]^3\cap\mathbb Z^3.
\]
Here \(P\) is the time profile times the partition cell and \(\tau_i\)
is spatial translation. All errors have fixed support in their own
frames. Every Schwartz seminorm of \(r e_{R,i}\) is uniformly bounded.

First use \(h^0\). Fix a sufficiently large \(N\). At each fixed
\(R\), for every sufficiently large second radius \(S\), locality gives
the [exact identity](VacuumSum.lean)
\[
  B(h_R^0,h_S^0)
    = \Big(\sum_i c_i\Big) B(P,h_N^0)
      + \sum_i B(e_{R,i},h_N^0).
\]
The canonical bump is nonnegative and equals one on the unit box.
Its weight sum is at least \(r^3\). The absolute error sum is at most
\(K r^2\). The ordered limit gives an eventual bound by one for the
absolute left side. The threshold for \(S\) may depend on \(R\).
Consequently \(r\, |B(P,h_N^0)| \le 1+K\) for arbitrarily large \(r\).
This gives [exact vanishing](VacuumCellZero.lean).

## Conservation and finite range

[VacuumRow](VacuumRow.lean) expresses the stabilized pairing as a
finite sum over translates of the second cell. Conservation permits
changing its normalized time profile. Exchange the two profiles by
symmetry, translation and \(j\mapsto-j\), then change the second
profile again. For any time profile supported in \([-M,M]\) with
integral one, this proves
\[
  \sum_{j\in[-2M-4,2M+4]^3\cap\mathbb Z^3} B(P,\tau_j P)=0.
\]
All terms outside this box vanish by spacelike separation.

For \(K_{ij}=B(\tau_iP,\tau_jP)\), the padding in \(I_R\) keeps the
complete row of every nonzero \(c_i\). [TileGrowth](TileGrowth.lean)
therefore gives the cancellation
\[
  \sum_{i,j} c_i c_j K_{ij}
   =-\tfrac12\sum_{i,j}(c_i-c_j)^2K_{ij}.
\]
On the finite range \(|c_i-c_j|\le C_1/r\) by the derivative bound
on \(b\). Each row has a fixed maximum number of entries. There are
at most \((2L+1)^3r^3\) cells. The contribution is bounded by \(C_2r\).
The error quadratic form has the same power by [TileCost](TileCost.lean)
and finite range. Positivity controls the cross term. No spectral
gap enters the estimate. Conservation and the ordered empty-word Ward
identity still require proof for the physical continuum sectors.
