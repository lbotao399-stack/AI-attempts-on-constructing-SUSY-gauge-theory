# Actual held one-step kernel: flat AP scalar, wave and normalized bond primitives

December 28 research only. This implements actual finite pieces of the literal unexpanded auxiliary kernel in the original AP overlap construction, not a sampled interacting continuum ratio. The numerical tests use structural admissible-form sizes and exact formulas from the primary proof, explicitly not a manifested chosen delayed physical schedule.

## 1. Held conditional law and what counts as an actual finite test

Use exact Mixed density overlap_mixed_density_dec25.md, blob d9614d156fe8705e2ec60d5159c7d216ebeb1789 §2(3), and the increasing Common Limits 6cb1cb6755310124994ad9b99596bf95b2c66336 §2. For held fine links V, output U, and the actual fixed choice records \(\xi\), the gauge likelihood at one auxiliary step is
\[
 K_s(U,V,\xi)=
   \ell_\xi(U,V)\prod_{b\ {\rm positive\ coarse\ bonds}}
         \frac{\exp[-\tau_s(1-\frac12\operatorname{Tr}(U_bQ_b(V,\xi)^{-1}))]}{Z_{\tau_s}},
 \quad \tau_s=\kappa_{\rm noise}\beta_{s+1},
 \quad Z_\tau=\int_{SU(2)}e^{-\tau(1-\operatorname{Tr}g/2)}\,dg .
\]
Here \(Q\) is the actual rooted predictor and \(\ell_\xi\) the original conditional choice likelihood (zero on excluded records), relative to its specified tag law. All occurrences of the same choice share the same outcome. \(\kappa_{\rm noise}>0\) is the fixed block stiffness, distinct from the physical collar shift; no numerical value of \(\kappa_{\rm noise}\) or of the selected fitted \(\beta_{s+1}\) is supplied in this theorem. The other factor is the exterior substitution \(\mathcal C_{e^{z_s/2}S_s}\), with centered source characteristic \(\Phi(\mathcal C_S v;\eta)=\Phi(v;S^T\eta)\) (Chain, c9c0d637e7553f0a75746d932f12cff6a0d4211e (2), original increasing variant in Spin history). At fixed two resolutions and choices this is a finite operator on the complete occupied coefficient space. No conditional Pfaffian normalization is imposed. The exact unexpanded scalar fit note explains how the whole conditional integrals would determine the fitted beta and wave numbers.

The primary data for the comparison column are Spin history overlap_schedule_bands_dec26.md, 74bd292239c35addb62e0774ca61a0914f78a452 §1(1)–(2): \(L_s\) powers of three, \(J_s\ge6\), \(m_s=J_s-1\), column \(L^{3/2}\) times the probability-box convolution, with the actual spin sign and coordinate-order averaged adjoint transports. At identity links, for a compatible flat branch these transports are the identity in the rooted frames. Repair 675aca93ccc4f06c717cfcd21657901feff34368 §1 leaves all identity links unchanged on their good neighborhoods. Thus the exact flat column is independent of the unchosen repair instructions there, up to the transported gauge frames. This gives an actual flat conditional-kernel algebra test. It does not mean that gauge fields are flat in the finite integral.

The original reference side is \(n_0=32\cdot3^{j_0}\) with \(j_0\ge1\), from Trajectory 861e6c03a5bd8857304e336f339076d1115f7b58 §1, and the Common reference can be a later original level as in Common (1). Wave 98e52052436fd601bd05b5449c38bdfced0c89c0 §1 requires a sufficiently large side, including \(2\pi/n_0\le e^{-L}\); AP Hierarchy d952bce1348f10fc89a440d6ccea41c82a26e0b8 §3 uses \(p=\pm q_f e,\ q_f=\pi/n_0,\ e=(1,1,1,1)\), the actual all-axis antiperiodic mesh. The proof does not give the selected numeric ratio plateau, bare coupling, stiffness, all delay thresholds or physical target. No table of these instantiated values was found in the earlier repository audit.

The finite tests below use literal \(L=3,J=6,n_0=288\) and related structural choices \(J=7\) or \(L=9,n_0=69984\); these obey the powers-of-three, minimum smoothing order, AP structure and the explicit wave frequency inequality. They are arithmetic tests of the exact original flat formulas, valid independently of the additional large-ratio/side/delay conditions. They are **not** declared actual selected Common hierarchies satisfying every analytic threshold. In particular the first full coarse structural mesh is already \(288^4=6\,879\,707\,136\) momentum modes and its single fine step \((3\cdot288)^4=557\,256\,278\,016\) modes. A direct dense full fine-spin matrix for this structural mesh would have dimension \(12(864)^4\); the originally selected mesh need not be this small. A genuine selected full unmarked finite integration cannot be run from the given repository manifest. Instead we can run exact reduced flat block and full flat scalar calculations.

## 2. Exact normalized held bond primitive

For a single held bond the original dimensionless argument is \(\tau=\kappa_{\rm noise}\beta_{s+1}\), and \(g=UQ^{-1}\). Normalized SU(2) Haar has radial density \((2/\pi)\sin^2\theta\,d\theta\), \(\operatorname{Tr}g/2=\cos\theta\). Therefore
\[
  Z_\tau=\frac2\pi\int_0^\pi\sin^2\theta\, e^{-\tau(1-\cos\theta)}d\theta
    = e^{-\tau}\sum_{n\ge0}\frac{(\tau^2/4)^n}{n!(n+1)!}.
\]
The series follows by expanding \(e^{\tau\cos\theta}\), odd moments zero, and
\[
 \frac2\pi\int_0^\pi\sin^2\theta\cos^{2n}\theta\,d\theta
   =\frac{(2n)!}{4^n n!(n+1)!}
\]
from the beta integral or its two-integration-by-parts recurrence. This includes \(\tau=0\) by continuity. The positive terms \(a_n\) have ratio \(\tau^2/[4(n+1)(n+2)]\), decreasing in n. An interval upper bound r<1 on the next ratio gives a tail bound \(a_n r/(1-r)\), with nonnegative lower tail. This is an actual stable normalizer formula for the literal original gauge likelihood, not a model replacement.

For a held fine predictor and unit Lie algebra direction \(A\) with inner product \(-\operatorname{Tr}A^2/2=1\), on the output variation \(U(v)=e^{vA}U\),
\[
 (\log K_b)'=\tfrac{\tau}{2}\operatorname{Tr}(Ag),\qquad
 (\log K_b)''=-\tfrac{\tau}{2}\operatorname{Tr}g
\]
at zero; the normalization \(Z_\tau\) is independent of U. At the held argument \(U=Q\) these are 0 and \(-\tau\). For the actual sine gauge path \(A_b=\delta_{\mu1}X_0\sin(q_gu_0)/q_g\) at that flat matched predictor on all bonds, the bond-likelihood logarithmic Hessian normalized per coarse site is \(-\tau/(2q_g^2)\), since the periodic sine squared average is \(1/2\). This is only the explicit **held** likelihood response before integrating finer links; it does not equal the fitted coarse physical Hessian, whose fluctuation/paired reference response is essential.

The portable exact-form interval primitive check_np_original_held_bond_kernel_dec28.js implements positive-series truncation (range \(\tau\le100\) for the displayed routine; larger parameters can use a stable series or angular enclosure), scaled alternating Taylor enclosure of the exponential, and an independent S³ radial composite-midpoint enclosure. With dyadic n equal subdivisions of \(u\in[0,1]\), the integrand \(2\sin^2(\pi u)e^{-\tau(1-\cos\pi u)}\) has derivative bounded by \(2\pi(2+\tau_{\mathrm{hi}})\); midpoint Lipschitz error is at most \(\pi(2+\tau_{\mathrm{hi}})/(2n)\). All normalizer series and independent angular intervals intersect in the three arithmetic regression inputs \(\tau=0,1,10\); these are explicitly **not** assigned to the original fitted stiffness/beta. The directed series enclosures are respectively exact 1, [0.415820830699410,0.415820830699424], [0.0242525362768864,0.0242525362768959]. At an actual supplied \(\tau\) interval the same positive-series/geometric-tail proof supplies the normalized likelihood and its held response. It does not evaluate the predictor/tag likelihood \(\ell_\xi\), or assert arbitrary unknown held choices are actually available for quadrature.

## 3. Exact flat spin graph, scalar and wave contribution

Use Bands overlap_occupied_bands_dec24.md, f7332454fb005e30cec2a97a8cb97eaced2631b5 (2)–(3) and Spin history (1)–(2). For a first step from bare to coarse (accumulated width L), centered p and aliases \(q_l=(p+2\pi l)/L\), define
\[
 k(q)=-1+\sum_\mu(1-\cos q_\mu),\quad
 \omega(q)=\sqrt{k(q)^2+\sum_\mu\sin^2q_\mu},\quad
 v(p)=\frac1L\sum_l h_L(q_l)^{2m}\frac{\sin q_l}{\omega(q_l)+k(q_l)}.
\]
The scalar \(h_L\) is the product of centered probability-box sine quotients in the four axes. This is the exact original smooth occupied band at the first step, not a replacement by a continuum \(2p/|p|^2\). All AP momenta are nonzero so the graph over plus \(X=-i(\gamma\cdot v)_{-+}\), \(X^\dagger X=|v|^2 I_+\), is well-defined. The coarse band projection has upper block \(aI_+\) with \(a=(1+|v|^2)^{-1}\), and lower-left \(aX\). It is the original \(P\) of Bands (3). All color dimensions are three.

For the fine bare graph \(v_f(q)=\sin q/(\omega+k)\), the filled-plus bra on the paired occupied wedge has positive contribution per complex q of
\[
    a_f(q)^3,\qquad a_f(q)=\frac{\omega+k}{2\omega}.
\]
Indeed the plus projection on each of the two plus spin columns times three colors has singular value \(\sqrt{a_f}\); its determinant modulus is \(a_f^3\), and the complete paired orientation is positive as in Words and Rectangular (4). At the coarse p the corresponding factor is \(a(p)^3\). The flat substitution leaves the filled-plus bra fixed and transfers the graph to exactly this coarse graph by Spin history (2). Its scalar factor \(\lambda_0\) is the ratio of the fine and coarse plus-vacuum coefficients, so the log contribution of the complete p,-p pair is
\[
 \log\lambda_{0,\{p,-p\}}
       =2\left[3\sum_{l}\log a_f(q_l)+3\log(1+|v(p)|^2)\right].
\]
The paired groups are distinct on the AP wave test. This formula is the positive scalar of the original rectangular transfer against the *old coarse paired reference*, not a guessed normalized determinant of a different coarse Wilson operator. It can be evaluated without enumerating the full exterior ket.

A trial real wave multiplies the centered graph by \(e^z\), preserving the filled-plus vacuum coefficient. From the overlap of the graph frame with \(X\) and the unnormalized graph with \(e^z X\), the additional ratio per complex p against the **unchanged** reference is
\[
     \frac{\lambda_z(p)}{\lambda_0(p)}
        =\left(\frac{1+e^z|v|^2}{1+|v|^2}\right)^6,
 \quad
     \partial_z\log\lambda_z(p)|_{0}
        =6\,\frac{|v|^2}{1+|v|^2}=6(1-a).
\]
No trial value of the actual wave is chosen. Equivalently this is the finite determinant of Integrand's \(e^{z\,\dim G_+/2}\wedge e^{-z(P_+-1/2)}\) compression to the old occupied range. The exponent six is its two plus spin components times three colors. The normalized relative output graph variation is the original Wave (3) \(D=-(1-P)P_+P\).

For the exact AP wave reading \(p=q_f e\), the symmetry of the full alias sum gives \(v_\mu=v_0\). Since
\[
      D_{+-}=-a(1-a)X^\dagger,\quad
      X^\dagger=2\sum_\mu T_\mu v_\mu,\qquad
      T_\mu=iP_+\gamma_\mu P_-/2,\quad
      \operatorname{tr}(T_0^\dagger T_\mu)=\delta_{0\mu}/2 ,
\]
the native spin/color contracted AP test \(W^\chi\) with factor \(2/3\), including \(D(p)-D(-p)\), is exactly
\[
               W^\chi(D)=-\frac{2v_0|v|^2}{q_f(1+|v|^2)^2}.
\]
This is the original *flat* graph response, not the actual integrated two-leg wave response \(W^\chi(F_s(z))\).

The portable directed checker check_np_original_flat_AP_wave_block_dec28.js evaluates the literal full alias block, the per-momentum scalar derivative, and its paired log contribution. It uses outward binary64 interval operations, Machin's arctangent series for pi, Taylor sin/cos, a square-verified square root, dyadic/atanh log, and \(\omega+k=\sum\sin^2q/(\omega-k)\) when \(k<0\) to avoid subtractive cancellation. Examples (inclusive conservative enclosures):

- \(L=3,J=6,n_0=288\), 81 aliases, \(W^\chi\in[-0.9999492450039592,-0.9999492449914505]\); paired log contribution \([-48.60705818618187,-48.60705818603598]\).
- \(L=3,J=7,n_0=288\), 81 aliases, \(W^\chi\in[-0.9999844837362699,-0.9999844837214089]\).
- \(L=9,J=6,n_0=69984\), 6561 aliases, \(W^\chi\in[-0.9999999993174896,-0.9999999992976293]\); paired log contribution \([-3846.7749472482255,-3846.7749472338282]\).

All are real original kernel mode components under the explicit structural AP formula, but no selected interacting scalar is contained in them.

## 4. Enclose the whole flat scalar without enumerating billions of momentum modes

The exact full finite flat scalar \(V_c^{-1}\log\lambda_0(1,1)\), with \(V_c=n_0^4\) the coarse site count, is the average over all coarse momenta of the single-block expression (one p contribution, not twice). Since the original stencil is invariant under all coordinate sign changes and permutations, this expression is invariant under that same action on the AP momentum mesh. Use the exact Fourier momentum multiplicity rather than a continuum Brillouin approximation. To avoid the singular principal graph pole in boxes near p=0, write the nonprincipal alias sum u, \(q=p/L\), \(d=L\sin q\), \(D=L^2(\omega(q)+k(q))\), \(A=h_L(q)^{2m}\); then \(v=u+Ad/D\) and Bands (5) gives
\[
 H=D(1+u^2)+2A d\cdot u+A^2(\omega(q)-k(q)),\qquad
       1+v^2=H/D .
\]
The principal fine factor times the coarse reciprocal factor satisfies exactly
\[
            a_f(q)(1+v^2)=\frac{H}{2\omega(q)L^2}.
\]
At p=0 the continuation is positive by \(H(0)=2\), so the full log expression has a finite removable limit. For every nonprincipal real alias use the elementary identity
\[
 \omega^2=1+2\sum_{i<j}(1-\cos q_i)(1-\cos q_j),\qquad
 \omega+k\ge\sum_i(1-\cos q_i).
\]
These follow directly from the Wilson k and ensure strictly positive interval denominators when at least one nonprincipal coordinate is separated from zero. In the principal box also intersect the interval for H with \(H\ge D\), valid by \(H=D(1+v^2)\) and continuity. For L=3 the exact centered box factor on each coordinate is \((1+2\cos q_\mu)/3\), removing all geometric-sum pole evaluations. The final bounded scalar expression is
\[
             3\sum_{l\ne0}\log a_f(q_l)+3\log\frac{H}{2\omega(q)L^2}.
\]

The full numerical checker check_np_original_flat_AP_scalar_full_dec28.js encloses that expression on boxes of the positive momentum quadrant using monotonic-piece interval sine/cosine, the directed elementary arithmetic of the block checker, and exact discrete AP counting. For \(n_0=288\) and \(N_b=8\) equal positive-axis bins there are exactly \(n_0/(2N_b)=18\) AP momenta in each bin. Sign and permutation invariance permit summing only sorted four-bin tuples with their exact multinomial permutation weight. The integer sum of these weights is \(N_b^4\). There are 330 sorted orbits; hence the uniform average of the interval box values with these weights encloses the entire actual finite-mesh flat scalar per coarse site. Its interval is
\[
       V_c^{-1}\log\lambda_0(1,1)
            \in[-36.99808463241561,-10.894663517415914].
\]
For numerical tightness the implementation intersects the two equivalent interval expressions \(a_f=(\omega+k)/(2\omega)=(1+k/\omega)/2\) before the log, a valid directed interval intersection. The full flat scalar wave derivative is also enclosed by applying the same exact bin weights to \(6(1-D/H)\); after the same pole removal \(D/H=(1+v^2)^{-1}\) lies in [0,1]. The N8 derivative/site interval is [0.0035652927877457903,2.4995721860474283]. This remains a response of the flat paired scalar, not a fitted interacting normalized wave.

This broad enclosure already covers every one of the \(6\,879\,707\,136\) coarse AP momentum modes and their full 81 fine aliases, without computing that many individual modes or using a continuum momentum density. It is not an estimate of the physical vacuum pressure or of the interacting residual \(\Delta_s\). A refinement uses the same exact discrete bin weights with \(N_b\) dividing \(n_0/2\); no fitted scalar is used to choose the interval. The direct N16 refinement of the same scalar calculation (before adding the wave derivative accumulator) was executed: 3876 sorted orbits with total weight 65536, log per-site interval [−30.411240092286192,−16.82985255484114]. The final portable script accepts an optional bin count (default 8) to repeat refinements with exact equal AP counts; the default N8 final script and wave derivative were independently replayed.

## 5. Actual remaining finite implementation boundary

The two elementary kernels, held normalized gauge bond and flat occupied spin scalar/wave, are part of the literal unexpanded original step and can now be evaluated numerically at their real finite structural inputs. For held links with every bond argument \(U_bQ_b(V)^{-1}=1\), the explicit normalized bond factor alone has log per coarse site \(-4\log Z_\tau\); the unknown actual tau is retained. For a compatible flat input ket with the original stationary scalar and wave, the preceding flat \(\lambda_z\) is multiplied by these bond factors and the actual fine constant/choice law in the original Integrand. None of the gauge integration or actual tag likelihood may be removed on this basis.

The full flat spin scalar test is more than a random matrix identity or one-mode numerical check. However \(\lambda_z(1,1)\) is just the stationary flat comparison contribution. The actual held output scalar \(p_s(U;z)\) integrates all finer gauge fields and the original shared choice distribution; its value is not \(\lambda_z(1,1)\). The actual wave fit also includes all nonflat fine inputs. The root predictor and tag/repair law in Repair §1 are genuine Borel finite-window rules, with uninstantiated chosen nets/cell constants and exact branch probabilities; not all are supplied by the scalar normalizer. The held reference \(H_s(U)\), transported path factors, gauge and matter stationary rows, original beta/stiffness and actual selected parameters, and effective interval enclosures of these conditional integrals are still needed. The full marked singleton short support map remains separate. No physical y/o, \(\rho/u\), actual common scalar fit value or E12 score is claimed.

## Independent review (944math, December 28)

ACCEPT held bond primitive exact scope. Independently replay τ=0,1,10 all series/angular intersect; Z(1) interval [0.415820830699410,0.415820830699424], Z(10) [0.0242525362768864,0.0242525362768959]. Haar S³ radial density gives e^-τ·2I1(τ)/τ = positive displayed factorial series; ratio b/((n+1)(n+2)) decreases, positive geometric tail rigorous (stopping threshold merely heuristic). exp scaling halves until ≤.5 exact normal dyad, Taylor alternating tail bounded. Angular dyadic midpoint u exact, derivative bound 2π(2+τ_hi), total midpoint absolute error Lip/(4n)=π(2+τ_hi)/(2n). Flat unit-direction g=e^{tX} trace cos t gives log first0, second−τ; normalized Haar denominator fixed. No actual selected beta/stiffness or gauge fit sample inferred.

ACCEPT flat AP block and updated log/wave ratio. Independently replay exact final JS same intervals all3 structural fixtures, alias counts81/81/6561. Directed endpoints after nearest operations, negative reciprocal monotone, sqrt adjusted by directed square interval, Machin atan omitted x^61/61 and alternating trig next-term remainder valid (tail decreasing |x|≤4), stable Ω+k=ss/(Ω−k) for kk<0, nonzero AP p. Symmetric v axes and actual sinc numerator ±sin(p/2) even power. Spin trace a=(1+v²)^−1, D_+-=−i a(1−a)γ(v); T0 trace −a(1−a)v0, color3×2/3 gives −2v0v²/[q_f(1+v²)^2]. Per complex p spin occupied2×color3=6 columns, plus projection singular √a each→a³; p and −p disjoint AP groups and complete paired bra positive gives logλ0 pair=2[3Σlog a_f+3log(1+v²)]. Wave determinant against OLD H [a+e^z(1−a)]^6, not normalized new graph determinant; derivative6(1−a) and X→e^zX correct. Directed log dyadic normalize y∈[1,2), atanh remainder 2t^65/(65(1−t²)), t∈[0,1/3], outward endpoints/log2 and monotonicity sound. Replayed final L9,n0=69984 intervals quoted, explicit q_g≤e^-9. No selected/full gauge fit inferred.

ACCEPT full AP scalar discrete enclosure and final intersection/derivative extension. Independently replayed exact N8 values 6879707136 coarse/557256278016 fine, 330 orbits totalWeight4096; final log/site [−36.99808463241561,−10.894663517415914], derivative/site [0.0035652927877457903,2.4995721860474283]. Pole removal a_f(q0)=D/(18Ω), (1+v²)=H/D gives H/(18Ω); p=0 interval extension finite positive. L3 sinc exact, Ω²=1+2ΣZ_i Z_j, Ω+k≥ΣZ_i≥0; clamp valid. Directed monotone trig piece and conservative extrema detection, sign/reflection alias bijection and axis permutation, equal positive AP bin counts, multinomial weights exact; no continuum momentum approximation. Extra af identity (1+k/ω)/2 and principal a=D/H∈[0,1] validate intersection and derivative. N16 author-only same algorithm refinement, not independent replay. Tiny CLI bin option added after replay. Exact held flat structural AP fixture and complete discrete scalar only; not actual selected delay hierarchy, gauge integration, source transport or physical fitted NP coefficient.
