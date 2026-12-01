# Arbitrarily small fundamental curvature with a negative thermal Wilson Pfaffian

For every sufficiently large even \(N\), there exist four constant fundamental \(SU(2)\) links on the ordinary periodic gauge torus with antiperiodic fermion time, and a negative Wilson bare mass \(m=-t_N\), for which the oriented adjoint Majorana Pfaffian is negative. They satisfy
\[
 t_N=\tau_0(2\pi/N)^2+O(N^{-4}),\qquad \tau_0>0,\qquad
 \max_p\|I-U_p\|=O(N^{-2}).
\]
The smallest singular value is of order \(N^{-4}\), and the negative sign persists under sufficiently small link and mass perturbations of that order. All fundamental plaquette traces are positive for sufficiently large \(N\). The plaquette action has a finite nonzero limit in the convention \(\sum_p(1-\operatorname{tr}U_p/2)\). The mass is of order \(g^2\) on the polynomial path \(g=2\pi/N\), and \(o(g^2)\) on \(g^2=K/\log N\). This is a pointwise result.

## Constant-link symbols

Write \(h=2\pi/N\), \(L_a x=a\times x\), and use \(U_\mu=\exp(ih\,a_\mu\cdot\sigma/2)\), whose adjoint action is \(\exp(-hL_{a_\mu})\). In the dimensionless thermal momentum grid \(q\in\mathbb Z^3\times(\mathbb Z+1/2)\) centered modulo \(N\), set \(H_\mu(q)=q_\mu I_3+iL_{a_\mu}\). The covariant shift is \(\exp(ih H_\mu)\), the Wilson color part is \(W=\sum_\mu[I-\cos(hH_\mu)]\), and the chiral symbol is
\[
 D(q)=
 \begin{pmatrix}
 I_2\otimes W-tI & K_h(q)\\
 -K_h(q)^\dagger & I_2\otimes W-tI
 \end{pmatrix},\qquad
 K_h=I_2\otimes\sin(hH_4)+i\sum_{j=1}^3\sigma_j\otimes\sin(hH_j).
 \tag{1}
\]
Use the Hermitian Euclidean gamma matrices whose spatial upper off-diagonal blocks are \(\sigma_j\) and whose temporal block is \(-iI\). Thus \(\Gamma D(q)\) is Hermitian for \(\Gamma=\operatorname{diag}(I_6,-I_6)\), with \(\det\Gamma=1\).

Take the charge matrix \(C=\gamma_1\gamma_3\) acting on spin. It obeys \(C^T=-C\) and \(C\gamma_\mu C^{-1}=-\gamma_\mu^T\). Because \(H_\mu(-q)^T=-H_\mu(q)\), the two Wilson blocks satisfy \(D(-q)^T=C D(q)C^{-1}\). Even \(N\) gives no momentum fixed by \(q\mapsto-q\), because the time indices are half-integral. In Fourier coordinates the skew form for \(CD\) pairs only \(q,-q\), with block
\[
 \begin{pmatrix}0&CD(-q)\\CD(q)&0\end{pmatrix}.
\]
Its ratio to the block Pfaffian with \(D=I\) is \(\det D(q)=\det D(-q)\). The full Fourier-basis determinant cancels in the same ratio. This gives the orientation from large positive mass and reduces the sign to one determinant per pair.

## Leading kernel and analytic retuning

Take \(p=(2,0,0,3/2)\). Use real parameters \(f,c\) in the lab amplitudes
\[
 (a_\mu)_{\mu=1}^4=
 \begin{pmatrix}
 537/1300&353/650&2f-54c/65\\
 0&3/5&2c\\
 9/13&-4/13&15c/26\\
 -33/650&-1341/2600&3f/2+72c/65
 \end{pmatrix}.
 \tag{2}
\]
For the leading Weyl symbol \(\mathcal K(H)=I_2\otimes H_4+i\sum_j\sigma_j\otimes H_j\), at \(c=0\) the determinant is
\[
 \det\mathcal K(H(p))=(100000000 f^4-252380000 f^2+152731961)/409600.
\]
Let \(f_0\in(1.23166,1.23167)\) be its simple root. The [exact certificate](certify_asymptotic_homogeneous.py) verifies the polynomial, the simple isolating interval, and rank five at the root.

Let \(r,l\) be the right and left null vectors of \(\mathcal K\), and \(W_2=\frac12 I_2\otimes\sum H_\mu^2\). Their normalized expectations of \(W_2\) are equal. Indeed rotate \(p\) to positive time by the \(1,4\) plane matrix with cosine \(3/5\), sine \(4/5\), followed by spatial rotations with cosines \(3/5,5/13\) and sines \(4/5,12/13\). The [symbolic input](symbolic_base.py) lists the matrices. The transformed array in (2) is \((5/2)[(3/10,0,0),(0,2/5,0),(0,0,c),(3/25,1/20,f)]\). The leading gamma matrices rotate by conjugation with the even Clifford generators, so the Weyl symbols are transformed by separate unitaries on the two chiralities. The matrix \(\sum H_\mu^2\) is unchanged under the rotation of its four indices. At \(c=0\) in the rotated frame, conjugation by \(\sigma_3\otimes I_3\) carries \(\mathcal K\) to \(\mathcal K^\dagger\) and commutes with \(W_2\). This proves equality of the two expectations. Call their common value \(\tau_0\). It is positive since \(H_2,H_3\) have distinct color kernels and their squared sum is strictly positive. The amplitude interval also gives \(\tau_0\le \frac12\sum_\mu(|p_\mu|+|a_\mu|)^2<20\).

Set \(t=h^2\tau\) and let \(P\) be the fixed two-dimensional null projection of \(\mathcal L_0=\operatorname{off}(\mathcal K)=\left(\begin{smallmatrix}0&\mathcal K\\\mathcal K^\dagger&0\end{smallmatrix}\right)\) at the base, with one vector in each chirality. Put \(Q=1-P\). The analytic matrix \(\mathcal L(h)=\Gamma D(p)/h\) extends to \(\mathcal L_0\) at the base. Its high block \(Q\mathcal L(h)Q\) is invertible nearby. Let \(S(h,f,c,\tau)\) be the two-dimensional Schur complement in normalized null rows. The parity identity \(\mathcal L(-h)=-\Gamma\mathcal L(h)\Gamma\) also holds for its Schur complement. Consequently \(S_{12}\) is even in \(h\), and \(S_{11},S_{22}\) are odd. The three real functions
\[
 \operatorname{Re}S_{12},\qquad \operatorname{Im}S_{12},\qquad (S_{11}-S_{22})/h
\]
are analytic through \(h=0\) and vanish at \((0,f_0,0,\tau_0)\). At that base the \(f,c\) derivatives of \(S_{12}\) are the matrix elements of \(\mathcal K_f,\mathcal K_c\), because the high-low blocks vanish. Their real Jacobian is certified nonsingular below. The last function has derivative \(-2\) in \(\tau\), while the first two are independent of \(\tau\) at \(h=0\). The real analytic implicit function theorem therefore gives unique local \(f(h),c(h),\tau(h)\) solving all three equations, even in \(h\) by uniqueness. Thus the exact reduced matrix is a scalar multiple of the identity.

## Nonzero reduced trace

Write \(R=(\mathcal L_0+P)^{-1}-P\). Along the retuned family use \(\mathcal L=\mathcal L_0+h\mathcal L_1+h^2\mathcal L_2+h^3\mathcal L_3+\cdots\) and \(\operatorname{diag}_{\pm}(X)=\operatorname{diag}(X,-X)\). Then
\[
 \mathcal L_1=\operatorname{diag}_{\pm}(W_2-\tau_0 I),\qquad
 \mathcal L_2=\operatorname{off}(-\mathcal K(H^3)/6+f_2\mathcal K_f+c_2\mathcal K_c).
\]
Here \(H^3=(H_\mu^3)_\mu\), and \(f_2,c_2\) solve the real and imaginary parts of \([P(\mathcal L_2-\mathcal L_1R\mathcal L_1)P]_{12}=0\). The diagonal third term is \(\operatorname{diag}_{\pm}(-I_2\otimes\sum H_\mu^4/24+\dot W_2-\tau_2 I)\), with
\[
 \dot W_2=\tfrac12 I_2\otimes\sum_\mu[H_\mu(f_2 H_{\mu,f}+c_2 H_{\mu,c})
                                +(f_2 H_{\mu,f}+c_2 H_{\mu,c})H_\mu].
\]
The term involving \(\tau_2\) has zero trace on \(P\). The Schur expansion gives
\[
 \operatorname{Tr}S=h^3d_3+O(h^5),\qquad
 d_3=\operatorname{Tr}P[
 \mathcal L_3-\mathcal L_2R\mathcal L_1-\mathcal L_1R\mathcal L_2
              +\mathcal L_1R\mathcal L_1R\mathcal L_1].
 \tag{3}
\]
Its linear trace vanishes by the equality of Wilson expectations. The expansion retains the complete Hermitian high block, including its Wilson coupling.

The modular computation in the certificate proves \(d_3\ne0\). The defining quartic is irreducible over \(\mathbb Q(i)\) by reducing at \(73\) with \(i\mapsto27\). Its monic reduction \(f^4-20 f^2-26\) has nonsquare quadratic-in-\(f^2\) discriminant \(66\bmod73\) and nonsquare constant \(47\bmod73\). A monic factorization into quadratics would either have zero linear terms in both factors or equal constants, since the coefficient of \(f\) vanishes. These checks exclude both and exclude linear roots.

At the Gaussian prime \(109\) with \(i\mapsto33\), \(f\mapsto1\) is a root of the same quartic. The verifier computes null vectors by cofactors, their projections by their Hermitian squared norms, and \(R\) by the displayed inverse. These divisions are all valid modulo the prime. It uses the two embeddings of \(i\) to implement algebraic conjugation. The Jacobian of the off-diagonal condition on unnormalized null vectors is \(25\bmod109\), and \(d_3=42\bmod109\). Since the quartic is minimal and all these reductions are defined, neither exact algebraic expression can vanish. The certificate uses no floating-point sign decision.

Thus the two equal eigenvalues of \(S\) have positive determinant for all sufficiently small \(h>0\). The high block has five positive and five negative eigenvalues at the base, and retains its inertia nearby. Therefore \(\det(\Gamma D(p))<0\), so \(\det D(p)<0\).

## All other thermal momenta

At the base \(\sum_\mu|a_\mu|<6\), and the strict bound persists near it. Thus the leading Weyl block at \(|q|>6\) is invertible, since its free part has smallest singular value \(|q|\) and its gauge correction has norm at most \(\sum_\mu|a_\mu|\). For \(|q|\le6\) the verifier excludes all 6,306 grid momenta other than \(p,-p\) by modular determinant checks at roots of the same minimal quartic. If any of those determinants vanished at \(f_0\), the quartic would divide its determinant polynomial and all the modular evaluations would vanish. No unresolved momentum remains. For each of the finitely many \(q\ne p,-p\) with \(|q|<24\), it follows that \(\det(D(q)/h)\to|\det\mathcal K(H(q))|^2>0\).

For unbounded \(q\) use the covariant difference form and the reverse triangle inequality:
\[
 \sqrt{2\langle v,W(q)v\rangle}
 \ge\left[\left(\sum_\mu |1-e^{ihq_\mu}|^2\right)^{1/2}
                           -h\left(\sum_\mu|a_\mu|^2\right)^{1/2}\right]_+
 \ge h[(2/\pi)|q|-6]_+
\]
for every unit \(v\), with momenta centered in the Brillouin zone. For \(|q|\ge24\) this gives \(W(q)>tI\) since \(\tau(h)<20\) at small \(h\). Hence those determinants are positive by accretivity and mass continuation. Exactly one pair is negative, giving the stated Pfaffian sign.

Finally the fundamental plaquette is the constant commutator of its two links. Its increment is \(-ih^2(a_\mu\times a_\nu)\cdot\sigma/2+O(h^3)\). The trace is positive, and the price is \(h^4|a_\mu\times a_\nu|^2/8+O(h^5)\). Summing gives the nonzero action limit \((2\pi)^4\sum_{\mu<\nu}|a_\mu\times a_\nu|^2/8\) at the base. In particular \(a_2,a_3\) are not collinear.


## Stability of the sign

At \(q=p\), the high block of \(\mathcal L\) has a uniform gap and the low Schur complement has its two singular values of order \(h^3\). The two block-triangular matrices in the Schur factorization and their inverses have uniformly bounded norms. Therefore the smallest singular value of \(D(p)=h\Gamma\mathcal L\) is of order \(h^4\). The charge transpose gives the same singular values at \(-p\). The other bounded momenta have a uniform gap of order \(h\) by their finitely many nonzero leading Weyl determinants. The remaining momenta have a uniform gap of order at least \(h^2\) by the positive real part estimate. Thus the full lattice operator has smallest singular value bounded above and below by positive constants times \(h^4\).

A mass perturbation changes its operator norm by the absolute mass change. The operator norm under link perturbations is bounded by a fixed multiple of the largest per-link change. Each directional term has two unitary shifts with fixed spin projections, and the adjoint map from fundamental \(SU(2)\) to \(SO(3)\) is uniformly Lipschitz. The Pfaffian sign is consequently negative throughout a neighborhood with mass and link radii proportional to \(h^4\), including nonhomogeneous compact links. Its curvature bound remains of order \(h^2\).

## Exact replay

Run `python3 -B certify_asymptotic_homogeneous.py` with NumPy and SymPy installed. It checks the defining polynomial, rational root interval, irreducibility, the nonzero reduced trace and Jacobian, and every bounded nonresonant grid momentum. The floating-point search is not part of this certificate.
