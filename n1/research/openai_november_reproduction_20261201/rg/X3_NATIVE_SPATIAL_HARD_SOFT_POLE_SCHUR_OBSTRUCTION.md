# Spatial self-averaging is not mass matching: actual hard/soft retained-channel Schur obstructions

Use Wilson–Majorana, literal AP time, \(\beta=4\log N\), even \(3\mid N\), \(1-\cos\theta=b/\beta\), \(\varphi=2\pi/N\), \(m=-b/\beta+\mu/N\) with bounded \(\mu\). This note concerns actual static non-Abelian spatial textures inside one real thermal-width angular jacket of the matched exterior, with the original fixed-field Pfaffian and source conventions. It refutes sufficiency of a spatial arithmetic mass average; it does not claim that these fixed fields exhaust any Haar conditional or give their probability. The companion note X3_NATIVE_SPATIAL_THERMAL_CAP_VARIANCE_FULL_PF.md establishes genuine finite-cap variance bounds for the first projected coefficient under an interacting all-mode Pfaffian.

## 1. Exact spatially varying protected band, with complete temporal spin

Take \(U_1(x,y,z,t)=e^{\theta_z T_1}\), \(U_2=e^{\theta_z T_2}\), \(U_3=e^{\varphi T_3}\), and \(U_4=I\). All links are native, static in time, and nonflat if \(\theta_z\ne0\). For \(p_1=p_2=0\), the pointwise-in-z spin-color subspace color \(w_+=(e_1+ie_2)/\sqrt2\), \(\gamma_1\gamma_2=i\), and its conjugate partner remains *exactly invariant*: \(K_1+K_2\) annihilates the extremal pair at each z separately, and \(W_1+W_2\) acts as \(w_z=1-\cos\theta_z\). Neither the z variation nor the temporal gamma matrices spoils that calculation, because \(\gamma_3,\gamma_4\) commute with the planar spin projector. Rephase the w+ sector by \(e^{i\varphi z}\), a single fixed physical spatial Fourier mode on this fixed torus. Its true direction-3 adjoint phase cancels that new phase at each covariant hop; after rephasing the full native restricted matrix is the Wilson matrix in z and time, with real site mass \(m+w_z\), spatially periodic and temporally AP. The other native modes are not deleted. The complete original static Pfaffian remains positive: the positive one-particle static spatial-to-temporal recurrence from the prior shell applies with arbitrary static spatial links and \(1+m+W_{\rm sp}\succ0\), allowing real continuation to a positive reference mass without AP zeros. For these fixed fields no source normalization by an unsigned or free Pfaffian is taken.

## 2. Exact period-two spatial texture: first moment zero, hard Schur drift survives

Take \(w_z=b/\beta+(-1)^z\delta\), \(\delta=d/\beta\), \(0<d<b\) fixed. Then each angle is an actual real thermal-width perturbation \(O(\beta^{-1/2})\) of the matched nonflat background, and the spatial first mass mean is **exactly** \(\mu/N\) (zero at \(\mu=0\)). The potential only couples rephased spatial Fourier momenta \(q\) and \(q+\pi\). At retained \(q=0\) the coupled \(q=\pi\) is a *hard* actual Wilson neighbor: both spatial Dirac sines are zero, and the latter's Wilson real part is 2. Choose either \(\gamma_4\) eigen orientation so that \(z_t=e^{\mp i p_4}\) denotes the native AP shift phase. The original block at these two momenta is
\[
 \begin{pmatrix}1+\mu/N-z_t & \delta\\ \delta & 3+\mu/N-z_t\end{pmatrix}.
\tag{1}
\]
Hence the exact retained \(q=0\) Schur operator is \(1+\mu/N-z_t-\delta^2/(3+\mu/N-z_t)\). At the zero-time-frequency diagnostic it has the mass shift \(-\delta^2/2+O(\delta^2/N)\); its exact real AP temporal poles are
\[
 a_\pm=2+\mu/N\pm\sqrt{1+\delta^2}.
\tag{2}
\]
The light pole obeys \(1-a_-=\frac12\delta^2+O(\delta^4+N^{-1})\ge c\beta^{-2}\), although the actual first spatial mean was correctly centered. This shift is deterministic and is not reduced by collecting more sites. It is a counterexample under the original nonflat spatial geometry, not an aggregate of independently reweighted slice gauges.

For a bona fide gauge-invariant pin one can use the earlier covariant \(B_2+iB_1\) from \(F_{12}\) with its positive local invariant amplitude \(\sin^3\theta_z\) divided out by a smooth cutoff: \(F_{12}=\sin^2\theta_z\,T_3\) still follows from the purely xy clover, and its native \(B_j\) shifts along x or y see the same \(\theta_z\). The denominator is \((-2\operatorname{Tr}F_{12}^2)^{3/4}\) on the chosen branch and is uniformly comparable to \(\beta^{-3/2}\); outside a disclosed range one can smoothly cap the local coefficient. This is a bounded-polynomial local gauge coefficient, not a nonlocal fermion source. Its spatial test at \(\varphi\) hits exactly \(q=0\).

The original clover current also gives the obstruction, without any decoration. In the alternating texture \(\theta_{z-1}=\theta_{z+1}\). Multiply the original four centered 23 loops at z and put \(A_z=e^{\theta_zT_2}\), \(B=e^{\varphi T_3}\). The pairs \(A_z BA_{z+1}^{-1}B^{-1}\), \(BA_{z+1}^{-1}B^{-1}A_z\) and \(A_z^{-1}B^{-1}A_{z-1}B\), \(B^{-1}A_{z-1}BA_z^{-1}\) cancel their in-axis vectors; their perpendicular components sum to \(4\cos(\theta_z/2)\sin(\theta_{z+1}/2)\sin\varphi\) in quaternion units. Hence
\[
 F_{23}^1(z)=F_{31}^2(z)=f_z:=2\cos(\theta_z/2)\sin(\theta_{z+1}/2)\sin\varphi,
 \quad F_{12}^3(z)=\sin^2\theta_z,
\tag{3}
\]
with all other spatial colors zero. The electric clovers vanish **as a fact** for this static configuration, not by deleting them from the current. The original Clifford combination \(\ell^\dagger(S_1-iS_2)\) with \(\ell^\dagger\gamma_1\gamma_2=i\ell^\dagger\) still cancels color 3 exactly and is \(2i\sqrt2 f_z\,e^\dagger w_+^\dagger\lambda\), \(e=\gamma_3\ell\). Keep its exact conjugate row at the other mark and physical spatial smearing \(p_3=\varphi\), with no sign modification. Let \(F=(f_{\rm av}, f_{\rm alt})\) be the real mean and alternating coefficient over z. The exact ordered normalized current in the frozen profile is
\[
 C_S(r)=8\sum_{\eta=\pm}|\langle v_\eta,F\rangle|^2
 \frac{a_\eta^{-r-1}}{1+a_\eta^{-N}},
\tag{4}
\]
where \(v_\eta\) are the orthonormal real eigenvectors of the constant mass matrix in (1), in the oriented nonwrapping arc. This is the full original AP denominator for each light or hard pole; both terms nonnegative in this source order. \(f_z>0\), \(f_{\rm av}\asymp N^{-1}\beta^{-1/2}\), \(|f_{\rm alt}|\le f_{\rm av}\). The light vector differs from \((1,0)\) by \(O(\delta)\), giving light weight \(\asymp N^{-2}\beta^{-1}\), not an accidental source cancellation. At \(r\asymp N\) and \(N-r\asymp N\), \(a_-<1\) implies \(a_-^{-r-1}/(1+a_-^{-N})\asymp a_-^{N-r-1}\) and \(a_+>1\) yields exponential suppression at order \(N\) for the other pole. Thus the actual nonzero original-clover residue itself is suppressed by \(e^{-cN/\beta^2}\) at fixed positive physical time. The adapted decorated \(q=0\) probe sees the same pole and cannot recover by polynomial normalization. These are exact fixed-field ordered probes (and their same Pfaffian); no ambient interacting OS or susceptibility lower follows.

## 3. Soft neighbors: spatial product tuning and loss of a fixed smooth mode

For arbitrary real periodic \(w_z\) in this protected band at zero temporal frequency, each \(\gamma_3\) grade has the exact scalar spatial matrix \(L_\sigma=\operatorname{diag}(a_z)-S_{3,\sigma}\), \(a_z=1+m+w_z>0\), with **periodic spatial** shift (after rephasing), not the temporally AP sign. Its physical spatial zero criterion is
\[
 \prod_{z=0}^{N-1}a_z=1
 \quad\Longleftrightarrow\quad \frac1N\sum_z\log(1+m+w_z)=0.
\tag{5}
\]
This follows by a one-sided actual spatial recurrence, not a commuting approximation. Writing \(\eta_z=w_z-\overline w\), \(\|\eta\|_\infty=o(1)\), the unique nearby root satisfies
\[
 m_{\rm band}=-\overline w+\tfrac12\,\overline{\eta^2}
       +O(\|\eta\|_\infty\,\overline{\eta^2}).
\tag{6}
\]
Indeed at the centered mean the averaged log is \(-\overline{\eta^2}/2+O(\|\eta\|_\infty\overline{\eta^2})\), and its mass derivative is \(1+O(\|\eta\|_\infty)\) uniformly in the relevant window. This is the systematic variance correction even if the empirical mean self-averages exactly.

The naive isolated \(q=0\) perturbative Schur resolvent has radius only \(O(N^{-1})\) against arbitrary scalar profiles. Its unperturbed hidden inverse norm is \(1/(2\sin(\pi/N))\asymp N\), and a first Fourier-mode modulation of size \(d/\beta\) already gives \(\|(Q L_0Q)^{-1} QVP\|\asymp N/\beta\). The degree-two coefficient nonetheless has an exact simpler form: pairing the nonzero Fourier q's gives \(\Re(1-e^{iq})^{-1}=1/2\), so the constant-mode Schur mass coefficient at zero mean is \(-\tfrac12\sum_{q\ne0}|\widehat\eta(q)|^2=-\overline{\eta^2}/2\). This algebraic cancellation of the imaginary soft denominators does **not** make the full Neumann series converge at thermal scale. Equation (5), rather than an exchange of that divergent series, proves (6) on the protected channel.

Even after exact product tuning, a fixed smooth spatial probe need not have a uniform overlap. For example set \(a_z=e^\epsilon\) on the first half circle and \(e^{-\epsilon}\) on the second with \(\epsilon=d/\beta\). This is realized by actual thermal-width angles at the same \(m\) if \(b>d\), and satisfies (5) exactly. A right zero mode of one \(\gamma_3\) spatial recurrence is \(u_z\propto e^{-S_z}\) with \(S_z\) growing linearly through the first half and dropping through the second. Its squared overlap with normalized constant rephased spatial smearing is
\[
 \frac{(\sum_z e^{-S_z})^2}{N\sum_z e^{-2S_z}}\asymp\frac1{N\epsilon}\asymp\beta/N,
\tag{7}
\]
since both geometric sums are of order \(\epsilon^{-1}\) when \(N\epsilon\to\infty\). The other grade peaks at the opposite interface. This is a controlled statement about spatial kernel overlaps, not a full time-current spectral estimate on this different nonconstant profile. A probe adapted to those actual localized modes would change the spatial test family; (7) is precisely why constant-mode residue cannot be inferred from mass tuning alone.

## 4. Independent spin-color anisotropy correction in the actual two-axis model

A second local effect exists even with no spatial momentum mixing. Take uniform but unequal \(\theta_1,\theta_2\) about their original color axes, \(a_j=1-\cos\theta_j\), \(s_j=\sin\theta_j\), with \(a_{1,2}=a\pm d_\beta\), \(a=b/\beta\), \(d_\beta=d/\beta,\ |d|<b\); set \(U_3=I\) for this zero-spatial-momentum test. The kernel of the actual \(K_{\rm sp}=s_1\gamma_1L_1+s_2\gamma_2L_2\) is the spin-correlated pair with color vectors \(n_\pm=(s_1,\pm i s_2,0)\) in the corresponding planar-spin spaces. For nonzero \(n\), \(L(n)v=n\times v\) satisfies \(L(n)^\dag L(n)=\|n\|^2I-nn^\dag\), so the hard spin/color complement singular gap is \(\sqrt{s_1^2+s_2^2}\asymp\beta^{-1/2}\) even when a naive eigenvalue calculation of the complex planar block is nilpotent. The real Wilson part is \(\operatorname{diag}(a_2,a_1,a_1+a_2)\). Its true projected mean on the moving kernel is
\[
 w_{\rm aniso}=\frac{a_2 s_1^2+a_1 s_2^2}{s_1^2+s_2^2}
  = a-\frac{d_\beta(s_1^2-s_2^2)}{s_1^2+s_2^2}
  = a-\frac{d_\beta^2}{a}+O(\beta^{-2}).
\tag{8}
\]
The complete static \(m+W_{\rm sp}\) perturbation is \(O(\beta^{-1})\), so its Schur correction through the *true* hard complement has norm \(\le C\beta^{-3/2}\) by the just-proved kinetic gap and Neumann. The leading harmonic-type mismatch \(-d_\beta^2/a=\Theta(\beta^{-1})\) for fixed nonzero \(d\) is larger and remains despite tracking the exact rotated local color kernel. This compares independent channel effects: hard momentum scattering gave the quadratic spatial-mass variance in (1), soft near modes invalidate a naive isolated-mode resolvent beyond (5), and hard spin/color anisotropy has its own systematic first nontrivial projection shift. No conclusion about prevalence, spatially varying generic gauge leakage, nor about a tuned asymptotic phase is inferred from this homogeneous anisotropic test.

Companion standalone `/agent_notes/lattice/odd0242/verify_X3_native_spatial_thermal_variance_and_Schur.py` passed 158 exact checks: genuine noncommuting rational SO(3) thermal-cap projection algebra, the alternating spatial clover, exact hard-neighbor AP poles (up to N=36), correct periodic soft zero/product wave, exact hard spin/color anisotropic singular and mass formulas, and the Stein score identities under exact correlated Gaussian polynomial integration. The full original Pfaffian Hessian and convex-cap variance bounds are analytic, not inferred from a surrogate sampled measure.
