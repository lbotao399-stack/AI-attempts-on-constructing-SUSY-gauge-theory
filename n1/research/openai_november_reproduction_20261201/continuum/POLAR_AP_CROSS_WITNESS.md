# An exact AP spectral cross-witness for a polar cubic

Let \(T\) be the positive physical Gauss/AP transfer of the original
signed Wilson–Majorana theory, \(Z=\operatorname{Tr}T^N\), and \(W\)
a self-adjoint odd unitary, such as the screened polar cubic.
All pairings below use the original AP trace. In a transfer eigenbasis
write \(\lambda_i>0\), \(y_{ij}=N|\log(\lambda_i/\lambda_j)|\), and
\(w_{ij}=(\lambda_i^N+\lambda_j^N)/(2Z)\). Zero eigenvalues, if present,
use the limiting hard-pair convention and zero-weight pairs are omitted.

For a bounded self-adjoint mark \(A\), set
\[
 p(A)=Z^{-1}\operatorname{Tr}(T^N A^2),\quad
 C_A(u)=Z^{-1}\operatorname{Tr}(T^{N-u}A T^u A).
\]
The exact spectral form is
\[
 p(A)=\sum_{ij}w_{ij}|A_{ij}|^2,\qquad
 C_A(u)=\sum_{ij}w_{ij}|A_{ij}|^2\,
 \frac{\cosh((1/2-u/N)y_{ij})}{\cosh(y_{ij}/2)}.
\]
Both original times appear. For \(W\) the weights sum to one. For
\(u/N\in[\delta,1-\delta]\), the kernel is bounded above by
\(2e^{-\delta y}\) and below by \(e^{-y/2}\).
Therefore a uniform positive lower of \(C_W(u)\) at such separations
is equivalent to positive weight bounded uniformly in a fixed
physical gap window \([0,M]\).

One sufficient direct condition is \(1-C_W(1)=O(N^{-1})\).
Log convexity of the original trace on \(u\in[0,N]\), together
with \(C_W(0)=1\) and time symmetry, gives
\(C_W(u)\ge C_W(1)^{\min(u,N-u)}\) for integer \(1\le u<N\).
But the fixed root pin can itself contribute hard weight, so
this direct one-step criterion is not necessary.

A less restrictive target uses a second, possibly nonunitary
bounded self-adjoint odd mark \(B\) with
\[
 \operatorname{Re}Z^{-1}\operatorname{Tr}(T^N B W)\ge c>0,\qquad
 p(B)\le b,\qquad N[p(B)-C_B(1)]\le d
\]
uniformly in \(N\). Indeed,
\[
 1-\frac{\cosh((1/2-1/N)y)}{\cosh(y/2)}
 =\frac{(1-e^{-y/N})(1-e^{-(N-1)y/N})}{1+e^{-y}}
 \ge c_0\min(y/N,1)\quad(y\ge1,\ N\ge2).
\]
Thus \(B\)'s squared pair weight above \(M\ge1\) is at most
\(d/[c_0\min(M,N)]\). The real overlap is the real part of the
weighted pair scalar product. Cauchy–Schwarz and \(p(W)=1\)
bound its high piece by \(\sqrt{d/[c_0\min(M,N)]}\).
Choose fixed \(M\) large enough. The low overlap is then at least
\(c/2\) for \(N\ge M\), forcing
\(\sum_{y_{ij}\le M}w_{ij}|W_{ij}|^2\ge c^2/(4b)\).
The exact original defect to be controlled is
\[
 p(B)-C_B(1)
   ={1\over 2Z}\operatorname{Tr}
           ([T^{N-1},B]^*[T,B]).
\]
For the native \(T=K^{1/2}vF K^{1/2}\), a multiplication mark
commuting with \(v\) gives the exact three-term \([T,B]\):
\[
 K^{1/2}v[F,B]K^{1/2}
 +K^{1/2}vF[K^{1/2},B]
 +[K^{1/2},B]vFK^{1/2}.
\]
The true thermal pairing of their sum is needed. Separate bounds
on bare electric mark squares do not substitute for it.

A finite parity-graded reference demonstrates the distinction.
Take \(T=\mathrm{diag}(1,1/2,1-1/N,1/2)\), with two even followed
by two odd states. Let \(W\)'s even-to-odd block be the real
orthogonal matrix \(\left(\begin{smallmatrix}3/5&4/5\\-4/5&3/5\end{smallmatrix}\right)\)
and the other block its transpose. Let \(B\) connect only the
first even and first odd state with matrix element one.
For even \(N\ge4\), the hard term gives \(1-C_W(1)\ge1/20\),
yet \(C_W(N/2)\ge9/100\). The cross-witness hypotheses hold
with \(c=3/20,b=1,d=1\). This is only a positive-transfer
structural fixture. The original model still needs an actual
witness \(B\) and thermal defect bound, or another origin of
low-band weight. No X3 closure or score change.

## A concrete same-history overlap witness

Write \(b=b_r\) for the unpinned screened columns and \(S=b^*b\).
Fix \(\kappa>0\) and set \(\chi=\det f(S)\), where smooth real \(f\)
takes values in \([0,1]\), is zero up to \(\kappa\), and is one
above \(2\kappa\). This is a smooth gauge-invariant cutoff even at
spectral multiplicities. On its nonzero support set
\(Q_0=bS^{-1/2}\) and \(B=\chi W(Q_0)\), where \(W(Q_0)\) is the
unitary cubic of those three columns. A smooth inverse-square-root
extension below \(\kappa\) implements the same formula at singular
\(S\); the mark there is zero. For the root-pinned \(W\) with
pin fraction \(\theta\) small enough depending on \(\kappa\),
 \(\|W-W(Q_0)\|\le C_\kappa\sqrt\theta\) on this support:
the two column matrices differ by \(O(\sqrt\theta)\), stay away
from singular Gram along the segment when \(\theta\) is small,
and CAR product differences are Lipschitz in the three columns.
In the original thermal state \(\omega\),
\[
 \operatorname{Re}\omega(BW)\ge
         (1-C_\kappa\sqrt\theta)\omega(\chi),\qquad p(B)\le1 .
\]
This follows already pointwise using unitarity of \(W(Q_0)\).
The same finite-matrix polar derivative bound and smooth cutoff
give \(\|\partial B\|\le C_\kappa\|\partial b\|_{\mathrm{HS}}\);
hence the deterministic root-average derivative-square bound
survives. It is not yet the one-step defect bound. The two concrete
requirements become an actual signed AP lower on the covariant
screened column Gram event and a genuine transfer defect estimate.
The rough-slice diagnostic in SCREENED_POLAR_ROUGH_SLICE_TEST.md
specifies a different gauge geometry on which this Gram cutoff
is instead zero at large \(N\).

For comparison, a matrix-valued unitary can have large electric
energy shift with bounded electric derivative square independently
of any transfer approximation. On \(L^2(S^1;\mathbb C^2)\) with
parity \(\sigma_z\), take
\(W(x)=\left(\begin{smallmatrix}0&e^{-ix}\\e^{ix}&0\end{smallmatrix}\right)\).
Here \((\partial W)^2=I\), but the kinetic operator
\(-\partial^2\) has expectation shift \(2n+1\) on the normalized
\(\psi=e^{inx}e_\uparrow\) conjugated by \(W\). The exact form
expansion contains a first-order cross term and the original
positive AP thermal pairing must estimate it. This is a
structural example, not a Wilson bound or counterexample.

## Higher screened powers yield a soft unpinned free witness

On the whole spatial torus, replace \(b_r\) by
\(\sqrt V(\mu^2G_U)^s E_r\) with fixed integer \(s\ge2\).
Uniform row bounds and the rough-slice suppression remain valid
since \(\|\mu^2G_U\|\le1\). The same electric mark bound survives:
in each term of
\(\partial G_U^s=-\sum_{a+b=s+1}G_U^a(\partial L_U)G_U^b\)
factor out the outside powers on the two sides of
\(G_U(\partial L_U)G_U\), with operator norm at most
\(\mu^{-2(s-1)}\). Taking the Hilbert–Schmidt norm over all roots
gives the previous bound with a fixed \(s\)-dependent factor.
The pin Gram remains positive because the pin root block of
\(G_U^s\) is positive. At flat links the constant mode is
unchanged and the unpinned Gram is a scalar matrix bounded
above and below by positive constants.

At flat links and mass \(m=\nu/N\) the Fourier weights of the
normalized unpinned rows are bounded by \(C_s(1+|k|^2)^{-s}\)
for centered integer spatial momentum \(k\). The cutoff \(\kappa\)
can be chosen small enough that \(\chi=1\) on this flat reference.
The flat Wilson one-particle energy and opposite sign partner
have absolute value at most \(C_\nu(1+|k|)/N\). Conjugating through
the flat quadratic Hamiltonian \(H_{\rm free}=-\log T_{\rm free}\)
preserves the linear CAR space and gives
\[
 \|[H_{\rm free},\Gamma_a]\|^2
 \le {C_{s,\nu}\over N^2}\sum_{k\in\mathbb Z^3}
         (1+|k|)^2(1+|k|^2)^{-2s}
 =O(N^{-2}).
\]
The sum converges for \(s\ge2\). The cubic product rule gives
\(\|[H_{\rm free},B]\|=O(N^{-1})\). For any bounded \(B\)
with finite thermal commutator norm the spectral representation
bounds \(p(B)-C_B(1)\) by
\(\sqrt{p(B)\,\omega([H,B]^*[H,B])}\): the deficit kernel is
at most \(y/N\), followed by Cauchy–Schwarz over the same pair
measure. The unpinned \(B\) therefore passes the defect test
in the flat tuned reference without the fixed pin's high
momentum component. This does not provide a high-band commutator
or an occupation probability for the original interacting model.
