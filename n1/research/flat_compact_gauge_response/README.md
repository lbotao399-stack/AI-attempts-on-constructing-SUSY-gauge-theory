# Twenty curvature responses of the whole compact Wilson step at the flat field

This calculation uses the entire fine Haar integral of the Wilson–Majorana step at proof pin [87d0081](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/87d00813a98f6242ccf32d16198f39d3de8b7e2f/n1). It extracts 20 finite, uniformly bounded linear combinations of its flat scalar response and calibrates them against 21 gauge-invariant lattice curvature operators. One combination of the 21 operators is invisible to the order-two momentum jet on these polarizations. Agreement with the extracted tensor is proved on the specified probes. Identification of the entire interacting jet, intrinsic coarse-background support and sector data are still open.

## 1. The coarse Hessian of the actual compact integral

Use the parameter choice, input class and flat real center of the [original-variable response theorem](../stage40_followup_20261124/extraction/original_variable_coarse_response.md), equations (1)–(7). Assume a periodic four-dimensional coarse box with each period at least three, use the trivial coarse connection and preserve the fine spin structure. Write \(Z(a;\chi,\eta)\) for the **unnormalized** retained density, with normalized gauge-block kernels, all original insertions and real coarse link increments \(\bar U_e=\exp(i a_e\cdot\sigma/2)\). The physical retained Berezin integration is a separate operation. The logarithm differentiated below is the logarithm of this density. Dividing by its zero-source value separately at every changed gauge field would delete the scalar response.

Set \(c=4/g^2\) and \(\tau(M)=\operatorname{Tr}(M)/2\). With \(M_e(U)\) the kernel's actual average over 81 fine transports, put
\[
 h_e^a=c\,\tau((-i\sigma_a/2)M_e),\qquad
 k_e^{ab}=-\tfrac c4\delta_{ab}\tau(M_e).
\]
For all coarse links and Pauli components the exact Hessian is
\[
 H_{ef}^{ab}=\partial_{a_e^a}\partial_{a_f^b}\log Z(0;\chi,\eta)
 =\langle h_e^a h_f^b\rangle-\langle h_e^a\rangle\langle h_f^b\rangle
       +\mathbf1_{e=f}\langle k_e^{ab}\rangle.                         \tag{1}
\]
Brackets denote division of the original inserted fine integral by that same source-dependent integral without the insertion, in the convergent/formal source coefficient algebra at the origin. They require an invertible scalar body, which the pinned cluster logarithm supplies at this center. Because the only varying factor is the numerator of the normalized block kernel, its first two logarithmic derivatives are the displayed \(h,k\). The Pauli anticommutator gives the factor \(-\delta_{ab}/4\). Twice differentiating the logarithm of the integral gives (1), including the coincident-link contact. The frozen scalar and the external retained Gaussian have zero coarse derivatives in this original-variable expansion. Thus the coarse derivatives of the full density logarithm, including every original source contact, come from (7) of the pinned theorem. The fine Pfaffian, its normalization and the gauge-kernel denominator remain in the brackets.

For the probe construction choose one Pauli component, say 3, for both marks. The calibrated lattice operators have the same normalization for each color axis. For the source-free gauge-invariant input, simultaneous global color rotations imply that its Hessian at the trivial connection has color tensor proportional to \(\delta_{ab}\). The norm estimates below also hold in the complete marked algebra, without assuming that a source-frozen component has this symmetry.

## 2. A finite-volume symbol and its displacement moments

Let \(E=3b/8\) and \(s=\sigma_{\rm coarse}(g)>0\) be the exact constants in (5), (7) of the response theorem. Retain the source/retained coefficient norm \(\|\cdot\|_*\) with its original marked radii and retained radius two. Decompose \(H_{(x,\mu),(y,\nu)}^{33}=\sum_P H_{P;x\mu,y\nu}\) by differentiating that theorem term by term. For each fixed \(x\),
\[
 \sum_{P\ni x} e^{b|P|}\sum_{\mu,y,\nu}\|H_{P;x\mu,y\nu}\|_*
     \le 2 E s^{-2}.                                                 \tag{2}
\]
Only Taylor monomials of coarse degree two contribute. Their ordered second derivatives count each coefficient at most twice, including the repeated-variable factorial. Both marked link origins belong to the connected support. This proves (2) for the scalar and for every original contact simultaneously.

For sites \(x,y\) let \(r\) range over all shortest periodic lifts of \(y-x\) in the coordinate \(\ell^1\) metric. Average with equal weights over the ties and denote this average by \(\mathbb{E}_r\). Then \(|r|_1\le |P|-1\) for an occurrence in \(P\). For real vectors \(p,v\), define a per-site, even momentum interpolation by
\[
 D(tp,v)=\frac1{V_c}\sum_{x,\mu,y,\nu,P}
       v_\mu v_\nu H_{P;x\mu,y\nu}\,\mathbb{E}_r\cos(t p\cdot r).
\]
At periodic allowed momenta this equals the even part of the physical diagonal momentum contraction with link amplitudes based at their origins. The spatial average also defines it for inputs lacking translation invariance. At other momenta this formula specifies the interpolation convention. Let
\[
 J(p,v)=-\frac1{2V_c}\sum_{x,\mu,y,\nu,P}v_\mu v_\nu
                           H_{P;x\mu,y\nu}\,\mathbb{E}_r(p\cdot r)^2.
\]
By (2), \(u^j\le j! b^{-j}e^{bu}\), and the real cosine Taylor remainder,
\[
 \begin{split}
 \|J(p,v)\|_*&\le K\,|p|_\infty^2|v|_\infty^2,\qquad
                   K=2Es^{-2}b^{-2},\\
 \|D(tp,v)-D(0,v)-t^2J(p,v)\|_*&
 \le 2 E s^{-2}b^{-4}|t|^4 |p|_\infty^4 |v|_\infty^2 .              \tag{3}
 \end{split}
\]
These constants are independent of the periods for the pinned one-step parameters. In particular no smallest nonzero momentum enters the inverse below. The separate contact in (1) belongs to \(D(0,v)\); its displacement is exactly zero in \(J\). No constraint is imposed on the possible flat holonomy response \(D(0,v)\).

## 3. Calibration against genuine gauge-covariant plaquettes

Use positive plaquettes \(P_{x,ij}\) based at \(x\) with \(i<j\). Define the traceless curvature field \(F_{ij}(x)=(P_{x,ij}-P_{x,ij}^{-1})/i\). It transforms by conjugation at \(x\). Index the six planes by \(01,02,03,12,13,23\). For any complex symmetric six-by-six matrix \(T\) the action
\[
 S_T=\tfrac12\sum_{x,A,B}T_{AB}\,\tau(F_A(x)F_B(x))
\]
is exactly gauge invariant. We use logarithmic-density sign throughout. Linearization along the selected Pauli component gives \(F_{ij}=\sigma_3(\Delta_i a_j-\Delta_j a_i)+O(a^2)\), with forward unscaled differences. Its exact flat Hessian symbol is the contraction of \(T\) with
\[
 w_{ij}(k,v)=(e^{ik_i}-1)v_j-(e^{ik_j}-1)v_i
\]
at momenta \(-k,k\). This expression extends the positive-plaquette Hessian according to the interpolation above: all nonzero couplings in its Hessian have relative coordinate components in \(\{-1,0,1\}\), unambiguous shortest lifts when every period is at least three. The Hessian is even after the symmetric scalar contraction. Since \(w_{ij}(tp,v)=it(p_i v_j-p_j v_i)+O(t^2)\), its \(J\) is precisely
\[
 Q_T(q)=q^T Tq,\qquad q=p\wedge v.
\]
This fixes both the factor two on off-diagonal coefficients and the normalization of the Pauli axis.

The following rule is a finite left inverse modulo one tensor. First take the scalar source-free part of \(J\) for bulk coefficients. Keeping \(J\) coefficientwise instead defines marked response probes obeying the same estimates; it does not turn the source contacts into bulk couplings.

1. For each plane \(A=ij\), use \((p,v)=(e_i,e_j)\) and set \(T_{AA}=J(p,v)\).
2. For each of the twelve unordered pairs \(A,B\) sharing an axis \(i\), use \(p=e_i\) and choose the signs of the two other basis vectors in \(v\) so \(p\wedge v=e_A+e_B\). Set \(T_{AB}=(J(p,v)-T_{AA}-T_{BB})/2\).
3. Denote \(a=T_{01,23},\ d=T_{02,13},\ f=T_{03,12}\). Take the two remaining probes
\[
 (e_0+e_2,e_1+e_3),\qquad(e_0+e_1,e_2+e_3).
\]
Subtract from each \(J\) its already calibrated diagonal and shared-axis contributions, then divide by two. The first result measures \(a-f\), the second measures \(d+f\). Adopt the representative \(f=0\) to report \(a,d\).

All 20 probes have \(|p|_\infty=|v|_\infty=1\). Equation (3) bounds each diagonal by \(K\), each shared-axis entry by \(3K/2\), and \(a,d\) by \(17K/2\): each last probe has four nonzero plane components and four already known shared-axis products. These are actual full-compact response coefficients under this projection. On the selected 20 rays (3) bounds the difference between \(D(tp,v)\) and \(D(0,v)+t^2Q_T(p\wedge v)\) through order four.

The missing direction \((a,d,f)=(1,-1,1)\), all other entries zero, gives twice the Plücker expression
\[
       q_{01}q_{23}-q_{02}q_{13}+q_{03}q_{12}=0
\]
on every decomposable two-form. The reconstruction above proves the converse: any symmetric tensor invisible on all probes has exactly this form. Its continuum tensor is the four-form direction. Taking \(f=0\) chooses a representative. The sector weight of the compact theory and the finite-spacing functional of that lattice plaquette combination are left undetermined by this quadratic jet.

## 4. Scope of the remainder

The projection sends a genuine compact Hessian to a gauge-invariant plaquette representative exactly calibrated on twenty rays. For *every* ray one can keep the exact residual
\[
 D(tp,v)-D(0,v)-t^2 Q_T(p\wedge v)
     =t^2\big[J(p,v)-Q_T(p\wedge v)\big]+R_4,                         \tag{4}
\]
with the explicit bound (3) for \(R_4\). Outside the twenty rays the bracket can require a Ward identity and control of finite-volume winding terms. Gauge covariance of the actual integral at allowed lattice momenta alone does not prove the tensor identity for its chosen interpolation at nonphysical momenta. The estimates also leave the zero-mark dependence at other base fields, sectors, the retained-fermion channels, and the unchanged joint-norm requirement in C12/C13 open. Equation (1) preserves source contacts in the actual kernel, while (3) controls their marked response at this center. The [midpoint Ward addendum](midpoint_ward.md) uses a different interpolation to bound the quadratic residual on every ray for gauge-invariant source-free input, with an explicit finite-volume winding term. Neither calculation claims milestone credit.

The [exact standard-library check](verify.py) rebuilds the 20-by-21 probe matrix, verifies its rank and invisible direction, and checks the reconstruction on every coefficient-basis tensor. [CurvatureProbe.lean](CurvatureProbe.lean), checked with Lean 4.19.0 and its standard library, proves the expanded Plücker identity by associativity and commutativity, the signed polynomial identity over the integers, and the kernel of the twenty explicit integer probes on integer 21-tuples. The compact integral, locality estimates, and Ward bounds are analytic arguments outside this formalization.
