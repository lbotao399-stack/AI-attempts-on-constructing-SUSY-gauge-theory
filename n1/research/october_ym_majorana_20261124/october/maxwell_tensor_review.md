# Unprojected stress and scalar–stress coefficients

Independent AI scope review by OpenAI Codex for Li Botao, November 26, 2026.

The October field `standard4` equals `materialB C none`, hence `torch (−1)`, the negative of the usual free Maxwell stress `Free.original`. Its Ward coefficient in this signed convention is $+1$. In the four Euclidean orthonormal axes, with metric components $\delta_{\mu\nu}$, it is
$$
\mathrm{standard4}_{\mu\nu}=-\mathrm{sheetEnergy}_{\mu\nu}+\delta_{\mu\nu}\mathrm{OScale},\qquad
\mathrm{sheetEnergy}_{\mu\nu}=
\sum_{\substack{0\le k<4,\,m\in G.\mathrm{ColorIndex}\\\mathrm{Euclidean\ and\ color\ metrics}}}
:F^m_{\mu k}F^m_{\nu k}:,
\qquad \mathrm{OScale}=\tfrac14\operatorname{tr}(\mathrm{sheetEnergy}).
$$
Here $m$ enumerates the orthonormal color components and the colons denote the Wick product. [Stress normalization][ward] · [Signed reference tensor][pilot] · [Positive torch][torch] · [Polynomial entries][stress]

For displacement $rn$, with $r>0$ and $n$ a unit vector, write $H_{ab}=g_{ab}-2n_an_b$ for the Householder reflection with its index lowered by the Euclidean metric $g_{ab}$. The equal-color two-form covariance is $(H_{\mu\rho}H_{k l}-H_{\mu l}H_{k\rho})/(\pi^2r^4)$. In either cross-pairing of the Wick product, orthogonality gives
$$
\sum_{\substack{0\le k,l<4\\\mathrm{Euclidean\ metric}}}
(H_{\mu\rho}H_{kl}-H_{\mu l}H_{k\rho})(H_{\nu\sigma}H_{kl}-H_{\nu l}H_{k\sigma})
=(4-1-1)H_{\mu\rho}H_{\nu\sigma}+\delta_{\mu\nu}\delta_{\rho\sigma}.
$$
Adding the term with $\rho,\sigma$ exchanged and summing colors gives, with $\mathfrak g$ the gauge Lie algebra,
$$
\frac{\pi^4r^8}{\dim\mathfrak g}\langle\mathrm{sheetEnergy}_{ab}(rn)\mathrm{sheetEnergy}_{cd}(0)\rangle
=2H_{ac}H_{bd}+2H_{ad}H_{bc}+2g_{ab}g_{cd}.
$$
Taking $g^{cd}/4$ gives $3g_{ab}$ on the right; tracing once more with $g^{ab}/4$ gives $3$. Hence $\langle\mathrm{standard4}_{ab}(rn)\mathrm{OScale}(0)\rangle=0$. The full stress coefficient for the Ward-normalized physical centered stress $T_{ab}$ in the constructed pure-gauge witness is
$$
\lim_{r\downarrow0}r^8\langle T_{ab}(rn)T_{cd}(0)\rangle_{\rm conn}
=\frac{4\dim\mathfrak g}{\pi^4}
\left[\frac{H_{ac}H_{bd}+H_{ad}H_{bc}}{2}-\frac{g_{ab}g_{cd}}4\right].
$$
Indeed the unselected scaling sends $r^4 T$ to `standard4` and $r^4\log(1/r)\Theta$ to $-\mathrm{OScale}$ for the actual centered trace $\Theta$. The moving-field comparison applies to both slots along a common subsequence of every null sequence. The common OPE transfers the separated result to every character, with bounded changes of centering. [Covariance][house] · [Two Wick pairings][wick] · [Both transported fields][scribe] · [Moving-field comparison][jets] · [Phase transfer][transfer]

For $SU(2)$ and $n$ along the time axis, let $t$ label that axis and $i,j$ denote distinct spatial axes. The limits of $\pi^4r^8$ times the ordinary connected correlators with component pairs $(tt,tt),(ij,ij),(ti,ti)$ are respectively $9,6,-6$. Reflection in the first OS slot changes the last sign. The scalar–stress single-log limit is zero at every orientation. The finer double-log limit, fixed independently by conservation, has temporal coefficient $-9/(4\pi^4)$ and transverse diagonal coefficient $15/(4\pi^4)$. In the selected phase the previously computed trace-projected temporal and shear coefficients, in double-log units, are $15/(8\pi^4)$ and $1/(8\pi^4)$. Dividing by the corresponding **full** coefficients gives
$$
\lim_{r\downarrow0}\log^2(1/r)\frac{\langle T_{tt}T_{tt}\rangle_{\rm trace\ projection}}{\langle T_{tt}T_{tt}\rangle_{\rm conn}}=\frac5{24},\qquad
\lim_{r\downarrow0}\log^2(1/r)\frac{\langle T_{ij}T_{ij}\rangle_{\rm trace\ projection}}{\langle T_{ij}T_{ij}\rangle_{\rm conn}}=\frac1{48}.
$$
Both pairs are evaluated on the time axis at separation $r$. [Conserved mixed pair](trace_stress_two_point.md) · [Trace-projected pair](trace_scalar_stress_potential.md)

**Ten independent stress vectors.** Use nine Frobenius-orthonormal traceless real symmetric polarizations of $T$ and the tenth insertion $\log(1/r)\Theta$. In the reflected Gram matrix at separation $r$ the time reflection in the first stress exactly cancels the two $H$ factors. In this basis $r^8$ times the matrix tends to the block diagonal matrix with blocks $(4\dim\mathfrak g/\pi^4) I_9$ and $3\dim\mathfrak g/\pi^4$. This gives rank ten for the original centered tensor components for all sufficiently small positive separations. The rank persists at every separation. The one-letter vector at positive time $t$ is the heat translate of the same label at any time $s\in(0,t)$. If $E(t-s)v=0$, self-adjointness and the semigroup law give $\|E((t-s)/2)v\|^2=0$. Iteration and strong continuity at zero give $v=0$. [Reflected field adjoint][adjoint] · [Action on positive-time words][heat] · [Semigroup identities][flow]

**Odd numbers of scalar insertions.** Under the Euclidean Hodge star $*$ on two-forms, $\mathrm{OScale}(*F)=\mathrm{OScale}(F)$ and $\mathrm{standard4}(*F)=-\mathrm{standard4}(F)$. The second identity follows by contracting two alternating tensors, giving $(*F)_{ae}(*F)_b{}^e=\frac12g_{ab}F_{cd}F^{cd}-F_{ae}F_b{}^e$ in abstract indices. The two-form propagator changes sign under $*$ on both ends since each Householder reflection reverses orientation. In a Wick cycle the conjugation of the product by $*$ thus supplies $(-1)^{\#\,\mathrm{edges}+\#\,\mathrm{stress\ insertions}}=(-1)^{\#\,\mathrm{scalar\ insertions}}$. Each cycle containing an odd number of scalars vanishes. Therefore every leading separated mixed moment and cumulant with an odd number of log-rescaled traces vanishes, with any number of stress components.

I checked all 256 stress–stress entries and both orders of all 16 scalar–stress entries by exact rational expansion on the six coordinate planes at displacements $(0,0,0,1)$, $(1,2,3,4)$ and $(-2,3,1,-1)$.

[ward]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Chart/Auth.lean#L17-L32
[pilot]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Atlas/Pilot.lean#L17-L25
[torch]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pert/Lifted.lean#L38-L44
[stress]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/MAXWELL/Stress.lean#L19-L27
[house]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/MAXWELL/House.lean#L19-L79
[wick]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/STRESS_FLUX/Pairing.lean#L219-L230
[scribe]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Chart/Time.lean#L52-L59
[jets]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/UV_STRESS/Focus.lean#L183-L196
[transfer]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Trace2/Transfer.lean#L112-L129
[adjoint]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Euclid/Null.lean#L158-L170
[heat]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Dynamics.lean#L54-L67
[flow]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Flow.lean#L94-L106
