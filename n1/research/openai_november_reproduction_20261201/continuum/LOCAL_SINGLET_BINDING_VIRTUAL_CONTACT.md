# Binding can defeat the flat virtual-occupation selection even for a one-gluino mark

Translation invariance, exact Haar projection and linearity in the bare
gluino do not suffice to extend the free occupation argument to an
interacting transfer. This finite-range countermodel retains equal free
hard quasiparticle energies, a true bare-hole derivative, both literal
source contacts and the original normalized two-arc pairing. It is
not the Wilson–Majorana transfer, and does not assert noncancellation of
its full electric-plus-magnetic Ward numerator.

## One-site gauge singlet

Use two fermionic adjoint triplets \(\alpha_i,\beta_i\) and a bosonic
singlet vacuum \(v\) plus one adjoint triplet \(g_i\), \(i=1,2,3\).
On the tensor product write \(n_g\) for the projection onto this triplet.
Set \(a_i=u\alpha_i+v_0\beta_i^\dagger\) and
\(b_i=u\beta_i-v_0\alpha_i^\dagger\) with real \(u,v_0>0\),
\(u^2+v_0^2=1\). This is an adjoint-equivariant canonical Bogoliubov
map. Use the true total bare-hole operator \(H_0=6-n_a-n_b\)
and the self-adjoint odd mark
\[
 A=\sum_i(b_i+b_i^\dagger)\otimes
        (|g_i\rangle\langle v|+|v\rangle\langle g_i|).
\]
The latter is linear in the bare gluino and contracted with a bosonic
adjoint. It is not the actual Wilson clover electric or magnetic field.

Write \(|o\rangle=|0\rangle\otimes v\),
\(|t\rangle=3^{-1/2}\sum_i\alpha_i^\dagger|0\rangle\otimes g_i\), and
\(|q_i\rangle=\alpha_i^\dagger\beta_i^\dagger|0\rangle\otimes v\).
Use the interacting positive transfer
\[
 X=e^{-L},\qquad L=E(n_\alpha+n_\beta+n_g)-(2E-\epsilon)|t\rangle\langle t|,
 \qquad E=\log 2,\quad e^{-\epsilon}=r=1-1/N.
\]
The two free dispersions are equal; the rank-one interaction is
even, on-site and gauge invariant, and lowers the
\(\alpha\)-gluino--adjoint-boson singlet from energy \(2E\) to
\(\epsilon=O(N^{-1})\). The full \(L\) stays nonnegative and
commutes with the complete local gauge action. The external
eigenvalues are \(\lambda_o=1,\lambda_t=r\); \(q_i\) have
eigenvalue \(z=e^{-2E}=1/4\), and their sum is a singlet.
All operators used below are restricted to the exact Haar singlet
space; the non-invariant coordinate components \(q_i\) only expand
that single virtual singlet line.

For the literal relative scalar deformation and symmetric mark take
\[
 X(s)=X^{1/2}e^{sH_0}X^{1/2},\qquad
 S(s)=X^{1/2}e^{sH_0/2}A e^{sH_0/2}X^{1/2}.
\]
Centering \(H_0\) subtracts an immaterial identity in the virtual
terms. In the CAR convention with all \(\alpha^\dagger\) before
\(\beta^\dagger\), direct computation gives
\[
 H_0|o\rangle=6u^2|o\rangle-2uv_0\sum_i|q_i\rangle,\qquad
 \langle t|A|q_i\rangle=-u/\sqrt3.
\]
The opposite orientation vanishes: \(H_0|t\rangle\) has a diagonal
part and a three-fermion component with one bosonic adjoint, while
\(A|o\rangle\) has exactly one fermion and one bosonic adjoint.
Thus its only possible intersection is the external diagonal state,
not the far band. In particular this statement does not use a
positive replacement for a sum of histories.

Let the far virtual cutoff plateau include the fixed gap \(2E\).
The exact joined response for those intermediate entries is \([B,A]\)
where \(B_{pq}=\tfrac12\coth(\tfrac12\log(\lambda_p/\lambda_q))(H_0)_{pq}\)
as in the far-virtual transport identity. Therefore the external
matrix element is
\[
 \langle t|[B,A]|o\rangle
    =2\sqrt3\,u^2v_0\, \frac{1+z}{2(1-z)}.
\]
This is also the leading frozen-contact coefficient since the
relevant endpoint \(\lambda_o=1\) is the upper window edge. The
operator \([B,A]\) is Hermitian, with the same real entry when
endpoints are transposed. Pairing these entries with the actual
bounded odd reader \(J=(|t\rangle\langle o|+|o\rangle\langle t|)\)
under the two original arcs of length \(a,b\), \(a+b=N\), yields
\[
 2\sqrt3\,u^2v_0\,\frac{1+z}{2(1-z)}
          \frac{r^a+r^b}{\operatorname{Tr}_{\mathrm{singlet}} X^N}.
\]
Since the finite singlet dimension is at most \(256\),
\(1\le\operatorname{Tr}_{\rm singlet}X^N\le256\), and
\(r^N\) is bounded below for all \(N\ge4\). Thus the original
normalization leaves a uniformly positive order-one contribution.
The reverse mark sign gives the reverse sign.

## Exact translation invariance

Put the identical site system at each site of any finite periodic
spatial lattice, with graded-commuting fermionic site algebras and
the product of full local Haar projections. Take the sum of site
Hamiltonians, the sum of bare-hole insertions, and the
volume-normalized zero-momentum marks
\(A_{\rm tot}=|\Lambda|^{-1/2}\sum_x A_x\),
\(J_{\rm tot}=|\Lambda|^{-1/2}\sum_x J_x\).
The modular cutoff of the scalar sum decomposes into site scalar
cutoffs because its energy differences are unaffected by spectator
states. The virtual commutators \([B_x,A_y]\) vanish when \(x\ne y\)
since \(B_x\) is even, and the cross-site reader trace vanishes by
local parity. Each spectator trace cancels its factor in the exact
product normalization. Thus both the selected local virtual
contribution and its order-one normalized coefficient survive at
arbitrary volume, literal zero momentum, and both arcs. The selected
external gap is always \(O(N^{-1})\); no absolute thermal energy
cut on spectator sites is imposed.

In the quadratic free selection argument, after a one-gluino mark
removes at most one hard gluino, another hard gluino forces a hard
physical external energy. The interacting binding projector shows
precisely which premise fails: hard quasiparticle bookkeeping on a
component without an estimate on the actual interacting energy.
An extension for original Wilson SYM must supply such a relative
comparison or use its particular signed contact cancellation.
