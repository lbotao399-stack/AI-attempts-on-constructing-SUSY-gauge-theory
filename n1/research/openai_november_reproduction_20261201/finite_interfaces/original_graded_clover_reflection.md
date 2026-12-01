# Original Wilson–Majorana graded reflection with electric clovers and a coincident pin

This uses the original signed Wilson–Majorana path integral and its existing positive physical transfer. It is not the November SU(5) donor, not an overlap regulator, and not a claim of pointwise Pfaffian positivity. Source conventions and the AP trace are the pinned [coherent source transfer theorem, equations (4)–(10), (21)–(24)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_running_domain/signal/sources/source_transfer_theorem.md) and the [canonical signed Wilson mass conversion, equations (1)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47d2c5de6e57f84328261c47aefac4ae17a6a7fb/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md). This supplies exact finite-cutoff reflection also for two temporally separated odd composites with completed time-oriented clovers and a literal equal-time collision. The class tested here has the entire marked slab strictly inside one half, and the unmarked gaps between slabs are retained.

## 1. True source adjoints, including a mixed contact

In canonical overlap units set \(b=m+4-\frac12\sum_i(T_i+T_i^\dagger)\), \(A=vF\) with \(v\) the spatial Wilson weight, and \(T=A^{1/2}K A^{1/2}\) on the physical gauge-invariant Hilbert space. Here \(F=e^R\det(b)\Gamma(b^{-1})e^{R^\dagger}\); \(b\succeq2591/2592\) on the signed cap. The outer-product Berezin map, not multiplication of separate half-density source operators, is the actual source:
\[
 F[\psi_{i_1}\cdots\psi_{i_p}\bar\psi_{j_1}\cdots\bar\psi_{j_q}]
 =c_{i_1}\cdots c_{i_p}F c_{j_1}^\dagger\cdots c_{j_q}^\dagger .
\]
The Grassmann sign of putting all \(\psi\)'s first is included. The hopping-normalized variables have the explicit additional factors of the pinned theorem; taking canonical units moves them into the field convention, not into an independent normalization of a correlation. Let \(\Theta_{\rm coh}\) conjugate the coefficients, exchange \(\psi\) and \(\bar\psi^T\), reverse the order of the word, and reflect the time label. Then \(F[O]^\dagger=F[\Theta_{\rm coh}O]\) after the labels have been brought to the corresponding reflected slice. For a normal-ordered word this is the operator adjoint of its \(c\)'s on either side of \(F\); for an arbitrary word the same Grassmann permutation sign remains. This is an antilinear **order-reversing** reflection in the original convention; the order-preserving reflection and graded phases of November SU(5) are not being imported.

For example, set \(a_i=F^{-1/2}c_iF^{1/2}\), \(d_j=a_j^\dagger\). The original contact calculation gives \(\{a_i,d_j\}=(b^{-1})_{ij}I\). For odd composites \(O=\sum_i f_i\psi_i\), \(P=\sum_j h_j\bar\psi_j\) based at the same slice, gauge contractions and spin coefficients included,
\[
 \widehat{P O}=-\sum_{ij}f_i h_j a_i d_j
              =\widehat P\,\widehat O-\sum_{ij}f_i h_j(b^{-1})_{ij}I.
\]
The second expression is a comparison, not the definition. For an electric coefficient these equalities are used at fixed neighboring link values before performing its kinetic-kernel integration. Adjoint conjugates that scalar and reverses all other factors. Full \(b^{-1}\) here is the uniformly accretive *spatial slice matrix*, not the many-time Dirac inverse or an inverse Pfaffian. The original disjoint spacetime EOM contact is a separate source identity.

## 2. Exact time-oriented electric clover adjoint

Work in temporal gauge on the marked slabs; leave the retained seam holonomy for the Gauss projection. At the clover base \((t,\mathbf x)\) write \(U_\pm=U_i(t,\mathbf x\text{ or }\mathbf x-\hat i)\) for outgoing/incoming spatial edges, \(V_\pm\) for those edges at \(t+1\), and \(W_\pm\) for those at \(t-1\). With link transport from head to tail as in the pinned Wilson convention, the four positive \(0i\) oriented plaquette matrices based at \((t,\mathbf x)\) are
\[
 V_+U_+^{-1},\quad U_+W_+^{-1},\quad
 W_-^{-1}U_-,\quad U_-^{-1} V_-.
\]
The first and last are future, the other two past. Local time reflection exchanges \(V\) and \(W\), sends each future plaquette to the inverse corresponding past plaquette, and fixes the base for its color contraction. Hence the real adjoint vector of \(F_{0i}\) changes sign and that of \(F_{ij}\) does not. No links on the electric halves have been removed.

For each of the two edges, let \(K_f\) be the ordinary positive scalar Wilson kinetic kernel multiplied by the real oriented leaf vector component. For an outgoing edge the component is a coordinate of the skew traceless part of \(U' U^{-1}\), and for an incoming edge one of \(U^{-1} U'\), with \(U,U'\) ordered by time. They are each antisymmetric when their time arguments are exchanged. Haar measure is unchanged and \(k(U,U')=k(U',U)\), so the marked operator is skew-adjoint, \(K_f^\dagger=-K_f\). If \(\mathcal A_H=v F[H]\) includes the coherent pin and the literal spin/color coefficient, the two location options inside the width-two marked slot are
\[
 J_L=A^{1/2}K_f\mathcal A_H K A^{1/2},\qquad
 J_R=A^{1/2}K\mathcal A_H K_f A^{1/2}.
\]
Adjoint exchanges \(L,R\), replaces \(H\) by its reflected coherent adjoint, and gives exactly the minus from the temporal leaf, e.g. \(J_L^\dagger=-A^{1/2}K\mathcal A_{\Theta_{\rm coh}H}K_f A^{1/2}\). This is proven for each leaf separately with open color indices, then summed and contracted as prescribed. It does not turn the time-directed kinetic factor into a local force. In the width-two block products of coincident pins are first combined into \(\mathcal A_{H_1H_2}\), not the operator product of the two dressed factors. If more than one scalar gauge coefficient marks the same kinetic link kernel, their product stays *inside* that scalar kernel; it is not a product of two kinetic operators.

At spinor level take the charge conjugation convention \(C\gamma_\mu C^{-1}=-\gamma_\mu^T\), Hermitian \(\gamma_\mu\), \(R_0=-C\gamma_0\) for the fundamental Majorana reflection. With \(s_0=-1,\ s_i=+1\),
\[
 s_\mu\bar\gamma_\mu R_0=R_0\gamma_\mu,\qquad
 s_\mu s_\nu\overline{\gamma_\mu\gamma_\nu}R_0=R_0\gamma_\mu\gamma_\nu.
\]
Indeed \(\bar\gamma_\mu C=-C\gamma_\mu\), and \(\gamma_0\) commutes with itself, anticommutes with the spatial axes. Thus \(\Theta\chi=R_0\chi(\theta t,\mathbf x)\) for the **full** \(\chi=\chi^E+\chi^B\) with its coefficients carried through the time reflection. The bare \(\Gamma_0\) insertion in \(T_0=\gamma_0\chi^E\) gives the separate relative sign \(\Theta T_0=-R_0 T_0(\theta t,\mathbf x)\). For complex test coefficients the anti-linearity conjugates them; one does not substitute a single spin projection for the original four outputs.

## 3. Original AP torus Gram with the two odd pins and a summed collision

On an even time torus \(N_t=2n\) place the cuts at 0 and \(n\), and put the AP seam at the far cut. The open coordinates \(t\in(-n,n]\) let \(\theta t=-t\) on every interior marked slot. This is a representative of the same antiperiodic field: moving an originally chosen seam rephases fermions in the intervening strip by \(-1\), changes each hop by its endpoint factors, and has unit Berezin Jacobian (even slice Grassmann dimension); it also rephases the literal endpoint of any affected odd pin. No reflection-time index is moved modulo \(N_t\) while forgetting the corresponding AP sign. Seam gauge holonomy remains Haar integrated; the complete gauge invariant slabs commute with Gauss projection. The exact thermal closure is the **ordinary** trace, not the supertrace with fermion parity.

A positive-time word \(F_+\) is a linear combination of literal ordered products of gauge-invariant source pins. One choice of generators is a complete odd clover–gluino pin at \(t_1\), another odd clover–gluino pin at \(t_2\) (a reflected coherent choice is allowed), and one even collision block at \(t_3\) carrying two same-slice coherent pins. Each actual temporal support includes its marked kinetic edges and endpoints. Require ordered nonoverlapping slabs strictly between the cuts. In ascending time convention let \([a_i,b_i]\) be the slab of marked operator \(J_i\); \(a_i=b_i\) for a local mark represented by \(\widehat O\), and \(b_i-a_i=2\) for the above two-step electric mark. The half-amplitude is
\[
 {\cal A}(F_+)=T^{a_1}J_1T^{a_2-b_1}J_2\cdots J_k T^{n-b_k}.
\]
The reflected half is its adjoint, by the exact reflected slot identities and order reversal. After the ordinary AP trace closes both halves, the original gauge-projected thermal expectation for the ordered product is
\[
 \omega_{\rm AP}((\Theta F_+)G_+)
  = \frac{\operatorname{Tr}_{\rm phys}
       ({\cal A}(F_+)^\dagger{\cal A}(G_+))}
      {\operatorname{Tr}_{\rm phys}(T^{2n})}.
\]
This follows directly from multiplication of the original local coherent kernels around the entire circle. At this finite volume the smooth marked kernels and local source blocks are bounded, and the positive unmarked thermal gaps give the needed Schatten classes. The parity of a word is retained; odd-even matrix entries vanish by conjugation by fermion parity, while odd-odd entries use the ordinary (positive) trace with no extra swap sign. This gives a Gram matrix for arbitrary finite families in the specified reflected domain, including odd words and the literal same-time contact. It does not claim arbitrary overlapping enlarged electric supports across a cut or equality with periodic thermal correlations.

For \(N_t=2n+1\) the far cut is instead the midpoint of the seam link from \(n\) to \(-n\), with coordinate box \([-n,n]\). The complete unmarked link crossing that cut is one positive \(T\). Write it as \(T^{1/2}T^{1/2}\) by its actual positive functional calculus; reflection does not change the literal one-step seam or assert a new local half-link measure. Replace the terminal factor of \(\mathcal A\) by \(T^{n+1/2-b_k}\) and the denominator by \(\operatorname{Tr}_{\rm phys}T^{2n+1}\). The same trace argument gives the Gram without restricting to an even temporal subsequence. The seam link must be unmarked, including all clover leaves; this comparison changes neither the local lattice measure nor the antiperiodic convention.

### Consequence for the existence strategy

Unlike the November chiral submission, original Wilson–Majorana can use a **native** marked finite-cutoff Gram mechanism for these tests, rather than construct an auxiliary positivity donor or prove equivalence to overlap. Any common controlled continuum limit of the appropriately renormalized ordered tests and their reflected pairings preserves finite-family PSD by entrywise convergence, provided the renormalized source dictionary respects reflection and its actual collision terms. The missing step is such a joint limit with tuned mass/coupling, continuum covariance/locality, and converged SUSY supercurrent/Ward/operator identities. A finite Gram statement does not itself furnish the RG bounds, fix the physical topological vacuum, or add a score increment.

### Exact replay

`verify_original_graded_clover_reflection.py` checks 11 full gamma and spin-reflection identities; 250 paired incoming/outgoing compact-link leaf swaps; eight exact non-diagonal coherent collision matrix entries with pairing; a finite sampled Wilson-kernel AP Gram including two distinct odd marks and a same-slice collision (wrong orientation, word ordering and replacing AP by supertrace are separate controls); and 72 independently computed literal AP one-mode Berezin correlations (even site/site and odd site/link cuts) against the Gram, including isolated odd words. The sampled kernel is a finite sign fixture, not the physical Haar integral. The analytic formula above uses the actual Haar/Gauss projected transfer.
