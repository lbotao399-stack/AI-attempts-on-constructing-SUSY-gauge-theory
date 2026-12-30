# Three explicit remaining original signed-axis fourth-order numerical detectors

Previous exact original proper-signed roster20:11:13 gives multiplicity 1 in (1,0) and 2 in (2,0) for the missing charge+ spin-(3/2,0) singleton numerical divergence contact, and none at lower orders. This note gives concrete independent coefficient tensors, so the unknown original fixed-scheme numbers can be read by three diagonal test derivatives, rather than a general symbolic rank.

Let p=(p0,p1,p2,p3) be the single relative normal momentum, with the actual original oriented axes. In the self-dual basis
\(e01+e23,\ e02-e13,\ e03+e12\),
define A as the self-dual components (without half factor) of the two-form \(A_{ij}=p_i p_j(p_i^2-p_j^2)\). It is a signed-axis equivariant nonzero vector polynomial. Set
\[
P=(p_0^2p_1^2+p_2^2p_3^2,\ p_0^2p_2^2+p_1^2p_3^2,\ p_0^2p_3^2+p_1^2p_2^2).
\]
The symmetric traceless diagonal polynomial is \(B=\operatorname{diag}(3P_i-\sum P)\). Proper signed permutations act on the three self-dual axes by signed permutation D and on P by its unsigned permutation, so \(B(hp)=DB(p)D^t\).

Define symmetric zero-diagonal C by
\[
\begin{aligned}
C_{01}&=p_1p_2(p_3^2-p_0^2)+p_0p_3(p_2^2-p_1^2),\\
C_{02}&=p_1p_3(p_2^2-p_0^2)+p_0p_2(p_1^2-p_3^2),\\
C_{12}&=p_2p_3(p_1^2-p_0^2)+p_0p_1(p_3^2-p_2^2).
\end{aligned}
\]
This is exactly 1/16 of the Reynolds average SUM (not normalized mean) of the seed matrix (E01+E10) times p1 p2 p3² under the 192 proper signed axes, using the actual D action and monomial coordinate action. Direct finite coefficient expansion gives the twelve displayed signed monomials and no others; the script source and output are in strict/check_original_signed_axis_spin_three_half_jet_basis851.js. Since the sum is a Reynolds invariant, C is equivariant; no separate sign guess. B and C are independent by diagonal/offdiagonal support, A is nonzero in the distinct summand. The already exact multiplicities prove completeness.

Fix an actual Clebsch chart of q⊗U=(1,0)⊕(2,0) in this self-dual vector and symmetric traceless matrix dictionary, compatible with the original q and U physical units. In this chart the numeric degree4 symbol of the original fixed T pair is precisely \(n_1 A\oplus(n_2 B+n_3 C)\). This is a direct affine parametrization of the unknown original finite three coefficients. With p as formal derivative variable (not i times physical Fourier momentum), choose g(x) compact and integral1 and χ(u)=1 near u=0, set the joint test \(\Phi_{a}(x,u)=g(x)u^aχ(u)/a!\). All lower jets vanish and the order4 jet is exactly the selected monomial indicator. In actual FullAction Contacts and derivative prescription, the field-valued contact outputs are centered and have zero vacuum one-point function, so the three numbers are read by
\[
\begin{aligned}
n_1&=\omega(T(V,U)_{A,0}(\Phi_{(3,1,0,0)})),\\
n_2&=\tfrac12\omega(T(V,U)_{B,00}(\Phi_{(0,0,2,2)})),\\
n_3&=\omega(T(V,U)_{C,01}(\Phi_{(0,1,1,2)})).
\end{aligned}
\]
The component subscripts are the fixed Clebsch chart linear contractions of the actual input labels, not new fitted fields. The factor2 in n2 is the B00 coefficient; A0 has p0³ p1 coefficient+1; C01 has p1 p2 p3² coefficient+1. Fourth-order delta derivative sign is +. More explicitly each right side equals
\[
-\sum_{\mu}\omega(T(J_\mu,U)_{\text{same chart}}(\partial_{x_0^\mu}\Phi_a))/d_a,
\quad d_a=1,2,1,
\]
using x_0 the ACTUAL divergence insertion coordinate (with derivative moving to its test before diagonal restrictions), not derivative in the independently chosen center x without its u derivative. Each is an actual held reference same-history finite detector and can be obtained by original completed Products limit if all named physical source premises hold. No arbitrary inserted current at a new regulator, no numerical values are supplied without these marked lattice/continuum detector readings.

This is the minimal scalar readout of the remaining three real or complex coefficients before any adjoint/reflection relation. Upon the actual original Spin-covariant change all three vanish. Their original fixed T values are those actual three measurements, or equivalently the relevant derivative of the specific finite Covariance correction. Neither their numerical vanishing nor multi-field Ward anomaly removal follows from this basis.

Exact script SHA256 79f45f63112f6bd995f85373d3ee4ec3ef445183ed03dfcae6c95e9c26d3df88 (source with final newline); exact stdout adjacent. Its output gives the diagonal seed projection 32 B and offdiagonal seed projection 16 C.
