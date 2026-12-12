# R175: a literal weak-field transverse E14 velocity can already be horizontal

D06 Issue #300 / PR #303, operator Renko6626, native ChatGPT Astra.
Original Wilson AP/P regulator, parent
842b9f9b999fb70c20a69a83a2cc2091f3a39ec4. Use the actual
endpoint-clover gauge vector of R158, not R173's homogeneous
axis coefficient deformation. This is a pointwise limitation of
gauge projection, not a failure of an averaged Ward identity.

Pick three distinct spatial directions ν, μ, j on an even torus
of side N≥4. Let \(T=-i\sigma_3/2\). At parameter s take
\(U_\mu(x)=\exp(s f(x_\nu)T)\), all other U equal identity,
with a real periodic f. Use the literal transverse real profile
\(\epsilon(x)=\epsilon(x_j)\) in the ν-directed E14 gauge vector,
e.g. the compensated fundamental sine with its unchanged factor.
All matrices commute in the same color axis, and all nontrivial
clover leaves are in νμ. Put \(n=x_\nu\) and
\(\Delta_+(n)=f(n+1)-f(n),\ \Delta_-(n)=f(n)-f(n-1)\).
In the original ordered fundamental clover
\(F_{\nu\mu}=(1/8)\sum(U_p-U_p^{-1})\) there are two leaves of
each of these increments. Since
\(\exp(zT)-\exp(-zT)=4\sin(z/2)\,T\),
\[
  F_{\nu\mu}(x)=
    [\sin(s\Delta_+(n)/2)+\sin(s\Delta_-(n)/2)]T .
\]
The original two endpoint weights agree because ε and f do not
vary along μ; the transported clover at x+μ is identical since
it commutes with U_μ. Thus the actual Y_μ equals ε times this
F (with the original common normalization) and all other
components of Y vanish. Its covariant divergence vanishes
**exactly**, for every s:
\[
 (\mathscr D_U^*Y)(x)=
 Y_\mu(x)-\mathrm{Ad}(U_\mu(x-\mu))^*Y_\mu(x-\mu)=0.
\]
It follows that every gauge subtraction, covariant or not, is
orthogonal in the unweighted link \(\ell^2\) norm:
\(\|Y-\mathscr D_U\varphi\|^2=\|Y\|^2+\|\mathscr D_U\varphi\|^2\).
In particular the finite-read filtered \(Y_M\) is exactly Y
for these actual fields, for all M.

The velocity need not be small compared with its natural linear
shear size. With \(f(n)=\cos(p n)\), \(p=2\pi l/N\) and
\(l\notin\{0,N/2\}\), the linear gauge velocity in direction μ is
\(-s\,\epsilon(x_j)\sin(p n)\sin p\,T\),
without an extra factor of the transverse emitted momentum.
For the fundamental sine in j and these nontrivial modes its
unweighted norm is \(c\,|s|\,|\sin p|\,|\epsilon|_{\max}\sqrt V\)
to first order at fixed N (the exact common color normalization
is c). The elementary plaquettes are as close to identity as
desired by taking small s. This is the nonlinear field version
of the surviving transverse shift in the free stencil. It
prevents inferring a uniform gain on the residual velocity
from gauge redundancy alone, not on its orientation pairing
Yr or its normalized source expectation. This time-independent
spatial example does not assert any negative sign, H4 lower
bound, or failure of E14 after the full contacts.

There is also an exact obstruction in the link \(\ell^1\) norm of
R174, not just its Euclidean norm. Choose the unit T axis. On
every periodic μ-line the T component of
\(\mathscr D_U\varphi\) is the ordinary scalar difference of
successive T components, since all the μ links preserve T.
It telescopes to zero, whereas the original Y component is
constant on that line. The triangle inequality on each line
and omission of the other nonnegative link terms give
\[
 \sum_e |(Y-\mathscr D_U\varphi)_e|\ \ge\ \sum_e |Y_e| .
\]
Equality is attained at φ=0. With coordinate l1 aligned on
the same color axis the argument is identical; any common
nonnegative fixed source weight \(|f_1(U)f_2(U)|\) only
multiplies both sides at that field. Thus there is no
pointwise source-weighted l1 gain on this example either.
This says nothing about the annealed probability of these
fields, profiled/clipped covariance, or the sign of Yr.
