# Complete joint temporal response on the independent mass-tuning line

Human operator: Li Botao (`lbotao399-stack`). Research and internal review:
ChatGPT, GPT-6 Astra Pro. Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149),
task `cliff40-15`, original theta-zero Wilson–Majorana B08.3.

**Outcome:** an exact positive two-source kernel and signed covariance
enclosures for the original determinant and integrated Ward numerator.
The actual signed centers and sufficiently small errors have not been
established. The reviewed score remains **1011/25 = 40.44**; the requested
**40.45 is not reached**. No ledger or acceptance criterion is edited.

## Input, scope and physical normalization

This packet is stacked on [PR 215](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/215),
commit `3734fd7bf60dbc9dc1726117697a5f45b7d5882e`, tree
`5c81c9901a8c01cd089e402efe9a649f49f95eae`. Its distinct branch is
`work/149-joint-response-20261129`, and its repository directory is
`n1/research/cliff40_20261126/15/b08_joint_response_20261129/`.
PR 216 is outside its input and write scope.

The unchanged physical domain is

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le\frac1{2592},\qquad
g_N^2=\frac1{\log N},\qquad\beta_N=4\log N.
\]

The inherited complete column notation \([\Phi]_{t,\chi}\) uses the
full physical trace and normalization

\[
\sum_a\left\|T^{(t-2)/2}T_{\chi_a}^{(2)}
T^{(N-t-2)/2}\right\|_2^2=N^3Z_Nc_2(t)>0.
\]

Thus \(\|[\chi]_{t,\chi}\|^2=1\). All spinor outputs, oriented
Pfaffian terms, source contacts and unequal thermal arcs remain.
The common fixed-parameter conversion from the inherited integer
transfer factors to half powers is proved for both even and odd
admitted periods. No derivative of that conversion is used.

## 1. Exact two-source calculation

The [kernel proof](kernel/complete_joint_temporal_kernel.md), equations
(9)–(10), evaluates the complete convolution:

\[
\begin{aligned}
&\int_{\mathbb R}
\frac{3\,dv}{144[\cosh(\pi v/3)+1/2]
[\cosh(\pi(s-v)/3)+1/2]}\\
&=\frac{s\cosh(\pi s/6)/12-\sinh(\pi s/6)/(6\sqrt3)}
{\sinh(\pi s/2)}.
\end{aligned}
\]

Its continuous value at zero, total mass and Fourier multiplier are

\[
\frac1{6\pi}-\frac1{18\sqrt3},\qquad
\frac19,\qquad
\frac1{(3+4\sinh^2E)^2}.
\]

Here \(E\) is the logarithmic transfer-eigenvalue ratio used in the
inherited reconstruction. The density is strictly positive and even.
The proof integrates the rational function exactly after the
exponential change of variable; every coefficient is displayed.

The joint source/time matrix is positive because its quadratic form
is the squared norm of the same complete linear combination of
\(T^{is}[\Phi]T^{-is}\). Its heterogeneous entries keep their signs.
The three-column Gram determinant then gives the signed-center
covariance bound in equation (12). Its first factor is the variance
of the reconstruction in the complete current column; its second
is the corresponding full source covariance. Equation (17) supplies
a separate enclosure centered at one third of the unfiltered mixed
pairing. Neither is a sign conclusion without actual center and
radius estimates.

A pairing of two reconstructed columns in one trace uses the
convolution above. A product of two original integrated amplitudes
uses two independent histories and the multiplier

\[
\frac1{[3+4\sinh^2E][3+4\sinh^2E']}.
\]

The kernel proof and physical specialization retain this distinction.

## 2. Original determinant and signed Ward numerator

The [physical calculation](physical/full_signed_current_enclosure.md)
specializes the covariance theorem to the actual readouts:

\[
\frac{c_1\tau_2-c_2\tau_1}{c_2^2},\qquad
\frac{s_2\tau_1-s_1\tau_2}{c_2^2}.
\]

The determinant uses the complete, unfiltered probe
\(\gamma_0[\chi]-(c_1/c_2)[\chi]\), whose squared norm is
\(1-c_1^2/c_2^2>0\). Equation (18) retains both its ordinary and
mixed \(\gamma_0\) moments. The numerator uses two independent
complete histories. Equations (19)–(27) display its signed center
and both covariance factors, including all factors of two and the
same \(c_2^2\) normalization.

The exact original identity \(S_0=\gamma_0\chi-2T_0\) gives

\[
\frac{s_2\tau_1-s_1\tau_2}{c_2^2}
=\frac{(\partial_0^c c_1)\tau_1-(\partial_0^c c_2)\tau_2}{c_2^2}.
\]

The electric–electric term cancels. The covariance determinant is
unchanged: the full electric–total-current determinant equals the
full electric–magnetic determinant. The signed interference remains
explicit in equations (12)–(14) and (27a)–(27d); it has no proved
small upper bound at the prescribed trajectory.

The coarse signed centers are original source readouts at \(t\pm3\);
their local covariance entries are original two-current readouts
at \(t,t\pm6\). The smallest admitted period has \(t-6=6\), so
the complete strips remain separated. The modular current moments
are additional unevaluated functionals; they are not falsely
identified with these local readouts.

The full integrated strip identity

\[
T_{B_0}^{(4)}
=-\frac{T^2T_{S_0}^{(2)}-T_{S_0}^{(2)}T^2}{2}
-mTT_\chi^{(2)}T
\]

retains every cubic, Wilson, product-rule, Bianchi and force term
and its coincident contacts. Complete connected mass and coupling
responses, including normalization subtractions and explicit source
derivatives, are recorded in equations (31)–(32). Two cubic sources
and the mass insertion retain their eight-gluino contribution.
PR 211 provides regularity of its declared raw physical readouts;
it supplies neither the new modular moments' derivative constants
nor physical central values.

## 3. Verification and independent review

The exact method programs and their deterministic receipts are
declared in [verification_manifest.json](verification_manifest.json).
Run the read-only packet replay from any working directory:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_joint_response_20261129/verify_packet.py --replay
```

The numerical dependency is SymPy 1.14.0. The kernel fixtures and
symbolic covariance identities test the stated finite algebra;
no fixture evaluates an SU(2) Wilson physical integral. Source-byte
checks and repository consistency checks are counted separately
from scientific method groups. The manifest binds the proof,
program, receipt and internal review bytes; it does not certify
an unevaluated physical estimate.

Kernel author: `/root/joint_kernel_34`. Physical specialization
author: `/root/joint_physical_34`. Root checked both derivations.
The distinct acceptance reviewer `/root/joint_acceptance_34`
reviews both proofs and applies the unchanged original criterion.
The physical author also independently reviews the kernel proof.
These are internal AI analytic reviews, not human refereeing or
formal proof verification. Their notes and frozen-byte records
are included in the packet. The published pull request records
the separate remote-tree and continuous-integration audit.

## 4. Unmet acceptance requirement

The new kernels and enclosures prove no actual endpoint signs,
determinant exclusion or sufficiently small regular residual.
In particular they do not construct masses satisfying

\[
\boxed{
g_N^2=\frac1{\log N},\qquad
|m_N|\le\frac1{2592},\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N)\longrightarrow0.}
\]

The first missing estimate is a simultaneous bound on the actual
signed centers and covariance radii in the physical calculation,
at the same admissible mass and \(\beta_N=4\log N\). The determinant
interval must exclude zero. A bracket must establish the two
integrated Ward signs with the necessary regularity, or a residual
argument must compare the actual numerator to that nonzero
determinant at the required rate. A small error relative only to
\(c_2^2\) is insufficient if the determinant remains uncontrolled.

The scalar kernel has total mass \(1/9\), but this fixed constant
does not provide an \(N\)-dependent small-error estimate. No
physical \(N=36\) integral was evaluated; such a finite check
would not replace the family argument. Exact roots, uniqueness,
uniform monotonicity, and a particular endpoint method are not
added to the unchanged acceptance criterion.

All input blobs and modes are preserved except one append-only
signed discussion entry on the new branch. The ledger, rubric,
prior PR 166 work, parent branch and PR 216 work are unchanged.
