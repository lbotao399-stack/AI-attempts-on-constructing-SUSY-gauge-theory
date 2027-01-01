# Two-point Gram criterion for matching the raw traceless displacement stress

Signed /root/np_coefficient_rg Dec28. This establishes a precise nontrivial sufficient ultraviolet matrix/Gram estimate for the missing raw stress normalization, with the ordinary N=1 one-loop exponent fixed. It is not a proof of the actual native same-history matching estimate or of a local contact coefficient. It separates raw off-diagonal stress/H/P normalization from the scalar C_T scheme.

## 1. Exact ordinary spin-two exponent

For gauge group SU(2) with one massless adjoint Majorana, the two parity-even, neutral, true symmetric-traceless spin-two physical primary directions are the gluon and gluino kinetic tensors. At weight four the only other neutral spin-two derivative of a weight-three current is the axial R improvement, which has the opposite improper parity. The even gauge curvature tensor of Spin(4) type (1,1) and the fermionic symmetric derivative type (1,1) give the two physical copies. Choose an off-diagonal component in the finite signed-permutation six-dimensional block (e.g. 12), so there is no trace or scalar mixing; the separate (2,0)/(0,2) selfdual curvature angular components have 2+3-dimensional restrictions, not this six-dimensional signed block. This is the relevant two-dimensional physical **multiplicity** space, not a claim that the full bare operators have no FE/BRST or profile null components.

The ordinary one-loop eigenvalues in the massless N=1 theory are exactly zero for total stress, and
\[
      \gamma_{\rm nc}(g)=\frac{20C_A}{3}\frac{g^2}{16\pi^2}+O(g^4)
\]
for the other spin-two direction, in the convention \(\mu\,d O/d\mu=-\gamma(g)O\). Primary [Bochicchio–Papinutto–Scardino arXiv:2403.09617v2 §8.3](https://arxiv.org/html/2403.09617v2) Eqs (114)–(115) use the 't Hooft coupling \(g_{\rm th}^2=C_A g^2\). At spin s=2 the first digamma expression equals \(11/6-1/3=3/2\), the second \(25/12+1+1/12=19/6\). Subtracting 3/2 and multiplying by \(1/(4\pi^2)\) gives 0 and \(5/(12\pi^2)\) in \(g_{\rm th}^2\) units. Independently the primary [Hatta–Rajan–Tanaka arXiv:1810.05116 Eq.21](https://arxiv.org/abs/1810.05116) QCD spin-two matrix in g²/(16π²) units has diagonal magnitudes \(16 C_R/3\) and \(8 n_D T_R/3\), opposite off-diagonal signs by momentum conservation. Substitute adjoint \(C_R=T_R=C_A\) and one Majorana \(n_D=1/2\) Dirac equivalent; the two magnitudes become \(16C_A/3\) and \(4C_A/3\), so 20 C_A/3 with the other eigenvalue zero. The one-loop color-factor substitution uses the single adjoint fermion loop factor one half and the rest of the usual gauge-fermion vertex color trace; no large-N estimate is transferred to SU(2) at higher orders. Neither ordinary source proves the lattice fixed matching.

With \(\mu\,d g/d\mu=-3C_A g^3/(16\pi^2)+O(g^5)\), the nonconserved fixed-reference field grows in moving canonically normalized field units as \(\beta_{\rm phys}^{10/9}\) and its squared Gram as \(\beta_{\rm phys}^{20/9}\) in the ordinary RG leading prediction. Here \(\beta_{\rm phys}=4/g_{\rm phys}^2\) and the logarithmic derivative is with respect to \(\tau=\log(1/r)\), not to \(\log r\). Indeed the norm-squared logarithmic slope of this direction is \(2\gamma_{\rm nc}\), and \(d\beta_{\rm phys}/d\tau=3 C_A/(2\pi^2)+o(1)\). The signs follow also from a fixed reference field expressed in the UV renormalized basis (inverse transport), not a bare UV operator transported to a fixed coarse reference.

## 2. A finite Gram-only sufficient theorem (no product of unknown ordered angle matrices)

Fix two independent physical vectors in this multiplicity space, \((\Theta_{12},X_{12})\), on the same actual selected Hilbert family, using a fixed nonzero reflected separated spin-two profile. Let \(G(r)\) be their positive two-by-two reflected Gram with the common free engineering factor removed. The physical stress normalization fixes \(G_{11}(r)\to c_\Theta>0\). The matrix may include arbitrary original finite field mixing; no diagonal form of the FIXED physical vectors is assumed.

The following **actual matrix matching** suffices. At each sufficiently small scale r and fixed ratio \(\ell\in[1,2]\), in one common source matching at scale r compare the separated matrix on r and r/\ell. Require its determinant ratio and relative quadratic-form maximum (including matching errors uniform on the actual normalized two-dimensional test space) to be
\[
\begin{split}
 \log\frac{\det G(r/\ell)}{\det G(r)}
       &=2\gamma_{\rm nc}^{(1)} g_r^2\log\ell+o(g_r^2),\\
 G(r/\ell)&\preceq
     [1+2\gamma_{\rm nc}^{(1)}g_r^2\log\ell+o(g_r^2)]\,G(r),
 \qquad \gamma_{\rm nc}^{(1)}=5C_A/(12\pi^2).
\end{split}
\tag{A}
\]
For the canonical ordinary matrix these follow by diagonalizing the leading anomalous-dimension matrix in the conformal spin-two primary basis (the one-loop source logarithms have eigenvalues zero and positive \(\gamma_{\rm nc}\)), and common finite source matrices act by the same congruence at both scales. The free Gram is positive and orthogonal in the leading primary eigenbasis; equivalently use the bounded canonical free Gram to form its self-adjoint logarithmic slope. Finite matrix pieces at order g² cancel in the SAME source comparison at fixed profile shape. Contact distributions do not contribute between the strictly separated reflected profiles. For the actual native theory, (A) requires the full same-history two-component normalized source matching and relative error in the matrix norm, not only the separated physical stress scalar or ordinary perturbation theory. In particular it must hold across the actual schedule via its allowed all-scale/paired-source continuation; a pointwise continuum calculation or single interior plateau is insufficient.

Assume (A) along a dyadic orbit r_n and the actual \(\beta_r\sim b\log(1/r)\), \(b=3C_A/(2\pi^2)\). Let \(b_n=\beta_{r_n}\). Telescoping the log determinant gives
\[
 \log\det G(r_n)=\frac{20}{9}\log b_n+o(\log b_n),
\]
since \(g_{r_n}^2=4/b_n\) and the sum of \(o(g²)\) on the orbit is \(o(\log b_n)\). The Loewner upper recursion in (A) gives
\[
    \|G(r_n)\|\le b_n^{20/9+o(1)}
\]
with the fixed starting Gram absorbed into the subpower. Thus the Schur complement transverse to the physical stress is
\[
  H_\perp(r)=G_{22}-|G_{12}|^2/G_{11}
                  =\det G/G_{11}=b_r^{20/9+o(1)}.
\]
This argument needs no bound on an ordered product of rotating two-by-two matching matrices. It uses the actual physical Gram on the same fixed basis and ordinary positive matrix algebra; it gives no physical inference if (A) not available.

## 3. Why this suffices to calibrate the raw off-diagonal stress, if its moving unit read is proved

Let \(V_N=c_N\Theta_{12}+d_N X_{12}\) be the separated physical quotient of the exact symmetrized original raw displacement stress, with its actual effective one-label column and discarded-array remainder. The off-diagonal Haar insertion of old displacement (8) is identically zero, so its bare leading stress is the sum of the original normalized gauge and fermion kinetic vertices (old (17),(19),(28), with actual collar coefficient). The scalar trace is not being ignored in the full problem; it is absent in this targeted component. Let q_N be a moving reference logarithmic age below the physical raw birth N; one can take its radius in an available common orbit after the corresponding support comparison. A sufficient actual source-specific estimate is
\[
          \|V_N-\Theta_{12}\|_{G(r_{q_N})}
                     =O(b_{q_N}^{-\delta})
\]
for some fixed \(\delta>0\). This is just a moving normalized relative unit comparison; it does not assert a bound on an arbitrary old physical inverse. Its expected leading Gaussian check uses the literal free kinetic derivative (28), exact principal clover curvature moment and already actual physical gauge/current spin units. Positive weak source coefficient, actual collar Hessian, frozen wave and all regenerated reads must be retained. To prove this quantitative estimate rather than o(1) with no rate, one must actually show the bare higher flat stencil residual has zero complete principal low read under each flat age, and use the inherited strong finite grade2 numerical model on the original raw stress two-source/detector list, with true long/guard tails and appropriate logarithmic-age room. A generic FE effective read error \(L(J_N)^{-9/10}\) cannot simply be called \(b^{-\delta}\). No proof of this raw stress list's complete normalized grade2 matching is made in this note.

Given (A) and this last estimate, relative positivity extracts the fixed physical coefficients directly:
\[
 |d_N|
  \le O(b^{-\delta})H_\perp(r)^{-1/2}
  =b^{-\delta-10/9+o(1)},
\qquad
 |c_N-1|
  \le O(b^{-\delta})+
       |d_N|\,|G_{12}|/G_{11}
  \le b^{-\delta+o(1)}.
\]
For the last bound \(|G_{12}|\le\sqrt{G_{11}G_{22}}\) and the Loewner estimate already control the potentially growing projection of the fixed reference X onto the stress direction. This avoids assuming that the old fixed nonconserved vector has bounded UV norm or fixed orientation. Thus the actual raw off-diagonal stress's separated physical quotient converges to the normalized \(\Theta_{12}\); the raw higher unread array separately vanishes by the actual one-label source estimate if it has the prescribed physical prefactor. The same argument can be applied to the other signed tensor component after its own native list comparison. This is a concrete way that a positive one-loop anomalous exponent could help the raw displacement normalization, even with unknown noncommuting full long matrices.

It STILL does not compute \(C_T\). The first derivative local translation contact with a scalar mass is a symmetric pure trace tensor \(\delta_{\mu\nu} C_T m\), and hence invisible in the off-diagonal component H/P comparison. Even an exact off-diagonal normalization or the accepted direct physical H/P graph limits does not remove the scalar FE/null-contact scheme. The separate scalar trace part and the raw uniform-displacement breaking row must be compared on the original local source, with the exact Euler/axial support defects retained. The new actual microscopic parity-even mass displacement has coefficient1 and physical residual \(1-C_T\); that precise trace contact comparison, not a separated spin-two result, is what evaluates the original scalar coefficient. No extra score or unconditional lattice perturbative match claimed.
