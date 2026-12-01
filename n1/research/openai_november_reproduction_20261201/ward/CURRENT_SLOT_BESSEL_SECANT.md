# One kinetic response controls the signed electric contact of the actual current

Keep the original AP Wilson–Majorana transfer, the same bare mass within the cap, \(\beta_N=4\log N\), all current marks, and the exact signed physical \(Z_N\). The only parameter varied below is the central kernel on one link of an otherwise unmarked kinetic slot. The actual evolved current (or its two nonreflected halves) is held fixed. This is a response variable, not a change of the regulated theory or a mass counterterm.

The setup is the same as the Ward packet character_slot_response_for_evolved_contact.md. For an irreducible link charge \(\ell\ge0\), use
\[
 k_\ell(x)=2I_{\ell+1}(x)/x,\quad
 \lambda_\ell(x)=k_\ell(x)/k_0(x),\quad
 L_\ell(x)=x\,\partial_x\log\lambda_\ell(x),\quad
 A_\ell=\ell(\ell+2).
\]
The removal of the trivial eigenvalue is just a scalar normalization of the varying probe. The unvaried original denominator and full marks do not change.

## Uniform Bessel control, including high irreducibles

For integer \(j\ge1\), let \(r=I_{j+1}(x)/I_j(x)\), \(a=2j+1\), \(v=x r'/r\), \(s=\sqrt{(a+v)^2+4x^2}\). The exact Riccati equation \(r'=1-r^2-ar/x\) gives
\[
 \dot v=a-(s-1)v,\qquad \dot{}=x\partial_x.
\]
As \(x\downarrow0\), \(v=1-x^2/[2(j+1)(j+2)]+O(x^4)\). The boundaries \(v=0,1\) give \(0<v<1\). At a zero of \((s-1)v-a\), its logarithmic derivative is \(4x^2v/s>0\), so \(\dot v\le0\). For the lower bound put \(F=(s-3)v-a\). It starts at \(-2\). At \(F=0\) one has \(\dot v=-2v\), \(a+v=(s-2)v\), \(\dot s=s-(s-2)v^2\), and \(s=3+a/v\ge6\). Hence \(\dot F/v=6-s-(s-2)v^2<0\), forbidding a crossing. Thus
\[
 -2v\le\dot v\le0,qquad
 \frac a{s-1}\le v\le\frac a{s-3}\quad(s>3).
\]
Summing \(j=1,\ldots,\ell\) gives \(-2L_\ell\le\dot L_\ell\le0\). In addition, \(s-1\le a+2x\), and \(2x\le s\le 2x+(a+1)^2/(4x)\). Thus for \(x\ge3\), uniformly in \(\ell\),
\[
 L_\ell\gtrsim\min(\ell^2/x,\ell),\quad
 A_\ell/x\le C(L_\ell+L_\ell^2/x),\quad
 |L_\ell-A_\ell/(2x)|
     \le C(A_\ell/x^2+A_\ell^2/x^3).
\]
No assumption of typical low charge is used.

## One positive reflected response suffices for an electric contact floor

In an original reflected slot let \(p_\ell\) be the actual positive current-weighted charge probability, keeping shape, source factors and mass fixed. At a true positive current norm define
\[
 R(u)=\sum_\ell p_\ell
       \frac{\lambda_\ell(\beta e^u)}{\lambda_\ell(\beta)},\qquad R(0)=1.
\]
If \(u>0\), the above slope estimate proves
\[
 R(u)\ge \mathbb E_p\exp[(u e^{-2u})L_\ell(\beta)],
 \qquad \mathbb E_p L_\ell\le e^{2u}\log R(u)/u.
\]
The same relative kernel produces the actual Bessel contact
\[
 r_\ell=1-k_\ell''(\beta)/k_\ell(\beta)
       =\frac3\beta\frac{k_\ell'(\beta)}{k_\ell(\beta)}
              -\frac{A_\ell}{\beta^2}.
\]
Here the equality is the SU(2) radial Bessel ODE; this is the full summed same-factor electric contact, not the square of an effective electric generator. The trivial ratio \(k_0'/k_0=I_2/I_1=1+O(\beta^{-1})\) follows already from \(0<v<1\) in its Riccati relation. If one fixed \(u>0\) has \(R(u)\le M\) uniformly in the actual sequence, the same response pays all moments of \(L_\ell\); in particular the global polynomial bounds above give
\[
 \beta\,\mathbb E_p r_\ell
       =3-2\mathbb E_p L_\ell+O_{u,M}(\beta^{-1}).
\]
For example **the one evaluated strict inequality**
\[
 \log R(u)\le u e^{-2u}(3/2-\epsilon)
\]
for a fixed positive \(\epsilon\) implies the actual same-mass reflected electric contact floor \(\mathbb E_p r_\ell\ge(2\epsilon-o(1))/\beta\). The pointwise scalar \(1-q^2\) is not positive as a signed transfer insertion for every representation, so this conclusion does not follow from its nonnegativity on individual gauge fields.

Here there is a strictly positive gauge-integrated stiffness response for a genuine reflected native magnetic source on **at least one** link of the empty slice, albeit without a useful scale. In fact \(R'_e(0)=\mathbb E_p L_\ell\ge0\) for each link. If every link's response were zero, the range of the evolved half-current after the positive kinetic dressings would lie in the jointly trivial gauge representation, constant on all links, with only a finite-dimensional Fock fiber. Indeed \(P_{\ell,e}\) commutes with the injective \(K_{\text{all except }e}^{1/2}\), so the vanishing for each link reduces to the same half after its spatial dressing. That would give finite rank. A nonzero native magnetic multiplication mark has infinite rank on the physical gauge–Fock space: multiply a nonzero local gauge-invariant source vector by linearly independent gauge-invariant scalar functions supported where the corresponding magnetic coefficient is nonzero. The compact gauge orbit space contains a nonconstant plaquette coordinate on such an open set. The magnetic contact floor is one actual way to certify the source does not vanish; choosing its creation adjoint if necessary gives a nonzero local vector. The true kinetic transfer and the common spatial multiplication factors are injective with dense range, so the evolved marked half of positive width still has infinite rank. Thus the sum of this empty layer's local normalized stiffness responses is strictly positive for the genuine magnetic mark at each admitted mass. This is a dynamical response sign, not a lower bound on its size, the two-electric contact, or the Ward mass sign.

## Same source and opposite arcs: one signed response for this part

For a mixed slot let \(p_\ell^L,p_\ell^R\) be the actual reflected **half-current** charge norms, so the original signed mixed coefficients can be written \(m_\ell\) with
\[
 |m_\ell|\le\sqrt{G_LG_R}\sqrt{p_\ell^L p_\ell^R}.
\]
All factors use the true \(N^3Z_N\); the products in the final Ward determinant will still use independently integrated histories. Choose the original oriented real reader after summing the slots, or keep complex coefficients and take the real part at the end. Set
\[
 G(u)=\sum_\ell m_\ell
       \lambda_\ell(\beta e^u)/\lambda_\ell(\beta).
\]
If the two actual positive reflected responses stay bounded at a fixed \(u_0>0\), applying the Bessel approximation with block Cauchy–Schwarz proves
\[
 \beta\,G_{w^2}=3G(0)-2G'(0)
       +O_{u_0,M}\big(\beta^{-1}\sqrt{G_LG_R}\big).
\]
All phases in \(G'(0)\) are retained. For a sufficiently smaller \(0<u<u_0\) this can use one finite signed response:
\[
 G'(0)=\frac{G(u)-G(0)}u+O_{u_0,M}(u\sqrt{G_LG_R}).
\]
Indeed \(\log[\lambda(\beta e^u)/\lambda(\beta)]=uL_\ell+O(u^2L_\ell)\), and exponentiating has remainder \(O(u^2(L_\ell+L_\ell^2)e^{uL_\ell})\). The exponential probes at \(u_0\) control it. This reduces **this contact piece only** to one oriented same-mass response and an ordinary row, rather than an independently estimated infinite charge mixture. Upper bounds for bare vacuum charge weights do not replace the necessary actual source probes.

The original Ward low-band filter can be imposed on complete transition labels *outside* a locally marked blob containing the varied kinetic slot. Apply the same argument to a direct sum over these external labels with the actual current weights and each complex probe amplitude put into one of the two halves; use their exact corresponding reflected norms, not a guessed common \(G(t)\). If a centered derivative shifts the whole blob, its low-band multiplier is at most \(\sinh\Lambda\), so the displayed absolute remainder gains this additional factor. No claim is made that these filtered reflected norms are comparable to the complete long current, or that a local slot response controls the remaining curvature and cubic terms. The positive contact floor and the integrated Ward mass sign are still separate: the native magnetic contact floor is a different local observable, and does not bound \(R(u)\) for the transported current.
