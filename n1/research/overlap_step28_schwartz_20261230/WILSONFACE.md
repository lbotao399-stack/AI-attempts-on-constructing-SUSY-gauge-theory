# A charged Fourier kernel from the four-link Wilson action

[Regulator and conventions](REGULATOR.md) · [Actual two-link density](DIRECT.md) · [Verification](VERIFY.md)

The question here is local. Do the vertices used in the reference
trace come from the Wilson Hessian with the indicated link convention?
The [entry theorem](ChargeLimit/GLInserts.lean) answers this for the
third Cartan direction. It includes the two opposite frequency
insertions with independent complex amplitudes.

## From link exponentials to the Hessian

Let \(D(z)=\mathrm{diag}(e^{iz},e^{-iz})\).
[On the real axis](ChargeLimit/GLTorus.lean) this is exactly
`Paper.arc 2`. With the stored link angles \(z_0,z_1,z_2,z_3\),
\(E_p(t)=\exp(tM_p)\), the path in [GLTransport](ChargeLimit/GLTransport.lean) is
\[
 E_0 D(z_0) E_1 D(z_1) D(-z_2) E_2 D(-z_3) E_3 .
\]
The signed tangent \(M_p\) includes a minus sign for each inverse
edge. Moving the diagonals to the right gives adjoint transports at
angles \(P=(0,z_0,z_0+z_1-z_2,z_0+z_1-z_2-z_3)\), followed by
\(D(\phi)\), \(\phi=P_3\). For real angles and real Lie algebra
directions the cost is \(1-\mathrm{tr}/2\) of the holonomy. We take
the complex extension of this polynomial in the matrix entries.

[GLSecond](ChargeLimit/GLSecond.lean) and [GLAction](ChargeLimit/GLAction.lean)
differentiate the matrix exponentials twice. Write \(d(M)\) for the
resulting second derivative of the cost at zero. The bilinear Hessian
is \((d(M+N)-d(M)-d(N))/2\).
[`exponential_hessian`](ChargeLimit/GLHessian.lean) proves a double
sum over the two insertion positions. Distinct edges occur in path
order. At the same edge the two products are averaged.

## Trace normalization and exact entries

The right colors are \(2iE_{01},2iE_{10},i\sigma_3\), with duals
\(iE_{10},iE_{01},i\sigma_3\) under \(-\mathrm{tr}(XY)/2\).
[Conjugation](ChargeLimit/GLRoot.lean) gives charges
\(\ell=2,-2,0\). For the left color on edge \(p\) and the right
color on edge \(q\), [the ordered trace](ChargeLimit/GLOrdered.lean) is
\[
 e^{i\ell(P_q-P_p)}
 \left(\cos\phi-\tfrac{i\ell}{2}\operatorname{sgn}(q-p)\sin\phi\right).
\]
[`wilson_identity`](ChargeLimit/GLWilsonIdentity.lean) evaluates the
Hessian for the two [sampled waves](ChargeLimit/GLBackground.lean).
On the \(m,n\) face their stored link origins are \(0,e_m,e_n,0\),
and the tangent row is conjugated at the outgoing momentum.

With \(k=ru,\ q=rw\) and background amplitudes \(x,y\) at \(q,-q\),
[`wilson_entries`](ChargeLimit/GLInserts.lean) identifies the
orientation average of this Hessian with the following three entries
of the [Wilson jet](ChargeLimit/GLFace.lean). All amplitudes are set
to zero after the indicated operations.

| operation | outgoing momentum | entry |
|---|---|---|
| value | \(k\) | \(r^2 H_0\) |
| \(\partial_x\) | \(k+q\) | \(r H_1\) |
| \(\partial_y\partial_x\) | \(k\) | \(H_2\) |

The [factorization](ChargeLimit/GLFactorization.lean) pulls a full
factor of \(r\) out of the single insertion before division.
[`gradient_entries`](ChargeLimit/GLInserts.lean) gives the analogous
scalings \(rR_0,R_1,r^{-1}R_2\) for \(r\ne0\), with the same
[adjoint phase](ChargeLimit/GLNeighbor.lean).
[`works_vector`](ChargeLimit/GLContact.lean) proves smooth extension
of the completed entries, including contact terms.
This is a local Fourier calculation at Wilson input. No identification
with a sequence of effective actions enters the proof.
