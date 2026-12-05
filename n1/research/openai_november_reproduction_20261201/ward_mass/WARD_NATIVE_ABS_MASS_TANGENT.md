# Native absolute-Ward mass tangent as a heat-bath Dirichlet pairing

Use the original complete finite-volume AP Ward row vector \(F(m,U)\), the existing positive weights \(\lambda_j\), \(A=\sum_j\lambda_j|F_j|\), \(a=\int WA\), the signed normalized rows \(\mu=\int WF/a\), and the actual reference \(\nu=WA/a\). Put \(r=F/A\) on \(A>0\). Neither the Wilson weight \(W\) nor the signed rows are modified. The complete-source mass jet supplies \(\pi=\frac12\operatorname{tr}[(I+D^\dagger D)^{-1}D^\dagger]\) and \(\epsilon=F'-\pi F\), including explicit mass dependence of the source when present. The following applies also at light-mass endpoints and at actual Dirac zeros; the only inverse in \(\pi\) is the positive Gram inverse.

## 1. Along the original scalar reader

For a fixed symmetric physical reader \(B\), let \(Q=\mu^T B\mu\) and \(z=2B\mu\) at the mass in question. With \(f=z^Tr\), \(e_A=A'-\pi A\), the first variation is
\[
 Q'=\frac{\int W z^T\epsilon}{a}
      -\frac{2Q}{a}\int We_A+\operatorname{Cov}_\nu(f,\pi).
 \tag{1}
\]
This follows by inserting the actual reference variation \(\nu'=W(A'-a'A/a)/a\), or by applying the vector quotient rule directly. If \(B\) itself moves, add \(\mu^TB'\mu\). At zero rows use the correct one-sided \(e_A\). At a candidate zero of \(Q\) the entire absolute-value normalization derivative cancels, but the covariance remains. In fact \(f\) then has mean zero and the covariance can be nonzero with \(\epsilon\equiv0\). This is useful when the endpoint proof only asks for crossing orientation. In all identities we keep the original sign and scale of \(B\).

## 2. Exact covariance identity and finite residual certificate

Let \(T_i\) be original single-link heat bath, as an operator on \(L^2(\nu)\); conditional probability is proportional to \(W A\) on the link fiber, not pure Wilson. \(T_i\) is an orthogonal projection, so the random scan \(P=L^{-1}\sum_i T_i\), \(L=\#\) links, is a positive self-adjoint contraction. For a trial \(u(U)\) define
\[
 h=\pi-\mathbb E_\nu\pi-(I-P)u .
\]
Then
\[
 \operatorname{Cov}_\nu(f,\pi)
 =\frac1L\sum_i\mathbb E_\nu\{\operatorname{Cov}_{\nu_i}(f,u)\}
   +\langle f-\mathbb E_\nu f,h\rangle_\nu .
 \tag{2}
\]
Here the outer expectation can be taken over exteriors only. In particular the absolute error after the displayed Dirichlet sum is at most \(\operatorname{sd}_\nu f\,\|h\|_{2,\nu}\). This does not require mixing, a gap or a Poisson solution: one can bound the residual of any trial, including a local computable ansatz. For the finite series \(u_K=\sum_{k=0}^{K-1}P^k(\pi-\mathbb E_\nu\pi)\), \(h=P^K(\pi-\mathbb E_\nu\pi)\); verify by exact telescoping. Its squared norm equals
\[
 \|h\|_{2,\nu}^2
 =\operatorname{Cov}_\nu(\pi,P^{2K}\pi).
 \tag{3}
\]
Thus a certified *stationary* time-lag score correlation itself can replace a bound on whole-chain TV. Alternatively, couple two chains started at arbitrary exteriors for \(K\) random updates. If certified pair-specific disagreement probabilities \(d_j\) are available, score oscillation controls the residual without converging every link:
\[
 |P^K\pi(U)-P^K\pi(V)|\le\sum_j \operatorname{osc}_j(\pi)d_j.
\]
The genuine uniform single-link oscillation, or its local-density version, is supplied by the Gram-resolvent subtraction. For telescope bounds along a restricted set one must either check hybrids or certify the total score change directly. None of these assumptions is automatically satisfied by a nonstationary empirical run.

## 3. An exact moving-mark disintegration for the measured summands

At a fixed exterior let \(Z_i^W=\int_i W\), \(w_i=W/Z_i^W\), \(a_i=\mathbb E_{w_i}A>0\), \(b=z^TF\). Because the original \(A\) cancels in the signed row, the inner summand in (2) is
\[
 \operatorname{Cov}_{\nu_i}(f,u)
 =\frac{\mathbb E_{w_i}[bu]}{a_i}
  -\frac{\mathbb E_{w_i}b\,\mathbb E_{w_i}[Au]}{a_i^2}.
 \tag{4}
\]
This formula is valid across moving row zeros; no minimum of \(|F_j|\) on the link is needed. A non-asymptotic specialization to the first finite-series trial \(u_1=\pi-\mathbb E\pi\): choose any constant \(c_i\) on this fiber and write \(v_i=\sup_{q_i}|\pi-c_i|\). Then
\[
 |\operatorname{Cov}_{\nu_i}(f,\pi)|
 \le \frac{v_i}{a_i}\,
  \mathbb E_{w_i}\left|b-\frac{\mathbb E_{w_i}b}{a_i}A\right|.
 \tag{5}
\]
The score change bound from the previous packet certifies \(v_i\) from the score at a staple center without a Dirac-gap hypothesis. A grounded computation can use intervals and one-link exact polynomial moments for the raw numerators in (4), together with certified intervals for the non-polynomial Gram score and \(A\); replacing the true \(\mathbb E_{w_i}[Au]\) by a Wilson-only average would miss a contact with the reference. The inequality makes clear why small signed means alone are insufficient: the centered signed mark can still be large, and the outer reference literally weights exterior by \(Z_i^W a_i/a\).

Proof of (2): subtract the residual, distribute \(I-P=L^{-1}\sum_i(I-T_i)\), and use the orthogonality of conditional expectation. Equation (3) uses reversibility of random scan (not an ordered sweep, unless the sweep is symmetrized). Equation (4) follows from \(\nu_i=w_i A/a_i\); (5) follows by subtracting \(c_i\) in the centered integral. The identities do not replace one physical history by another or normalize the original interacting current by a bare comparator.

The companion exact verifier passes 4,610 exact modular assertions over prime 1,000,003 using signed moving marks, positive Wilson-like finite fields, regular rows and actual zeros, exact random-scan Dirichlet decomposition, stationary lag equality, and a crossing fixture where dropping covariance gives the wrong derivative. These are finite algebraic replays, not a claim of a physically evaluated light endpoint or an unrestricted sign at the prescribed RG coupling. The next measurable quantities are the conditioned pairings (4) and the *signed reader’s* actual outer variance and lag residual, all on the original reference.
