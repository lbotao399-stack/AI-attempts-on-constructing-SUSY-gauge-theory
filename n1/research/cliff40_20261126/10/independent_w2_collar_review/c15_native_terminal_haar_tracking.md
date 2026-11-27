# Single native terminal link: conditional SU(2) Haar and noncentral class jets

Original pins and fixed incoming masses/source convention as c15_native_mixed_schur_score.md. Literal October Block.lean at yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464, blob b5b53828c5fb3fe94e1a69a4b0a24625371290ad: noise uses product of per-link translated normalized weights; noise_mass integrates each independently under full terminal Haar. Fix one original terminal link e, all other V, fine U, native labels and gauge prediction q. Left generator T=(0,a) in unit-quaternion conventions. z=penalty×incoming Rep.beta held fixed; A,B,M are exact original mark, mass derivative and body mass score from the companion note, independent of V_e on THIS fixed incoming history. The density factor in e is K(V)=exp(z Re(Vq^-1))/Z(z), Z(z)=2I_1(z)/z (continuous at 0).

## Full Haar versus genuinely noncentral class

Full Haar dV: ∫K=1 and ∫K(V) S_a(V)=0, where S_a=∂_τ log K(e^{τT}V)|_0. Exact cancellation by left invariance, conditional on each U/tag separately, so also after multiplying by A, M, B+AM. This is the originally projected measure in which the *single edge is marginalized without selection*. It says nothing about native fixed-V mixed response or a support selected from V.

For an admitted observable that averages a fixed noncentral conjugacy class rather than the whole link, put V=(c,s n), c=cosθ,s=sinθ, n uniform on S², and q=(q0,Q), R=|Q|, t=z s R. Under class Haar, exact integrated raw body factor and first left-angle jet are
  W= exp(z c q0) sinhc(t)/Z(z),
  J_a= W z (a·Qhat)[c R−s q0 L(t)],
  L(t)=coth(t)−1/t, L(0)=0.
Take J_a=0 when R=0. Indeed r=Re(Vq^-1)=c q0+s n·Q and r'_a=−s(a·n)q0+c a·Q+s(a×n)·Q. Tilt exp(t n·Qhat) makes E[n]=Qhat L(t); the cross product averages to zero. No claim of zero jet at noncentral class. The derivative is of K(e^{τT}V) against the *frozen reference class*, not radial θ derivative and not a Haar re-normalization of every translated class. Radial differentiation instead gives W z[−s q0+cR L(t)], a useful order/convention negative control.

Factor the original remaining body into `u_rest`, stripping only K_e. Before original fine/tag integration, the eight zeroth and mass/angle jets are now exact deterministic readings:
  u = u_rest W,  u_l = u_rest M W,  u_t = u_rest J_a,  u_lt = u_rest M J_a;
  v = u_rest A W, v_l = u_rest (B+AM) W, v_t = u_rest A J_a,
  v_lt = u_rest (B+AM) J_a.
Both scalar orders agree and retain BS via B J_a. This is a Rao–Blackwellization of raw integrals under a declared terminal-average law. A ratio of its integrated jets is the derivative of the aggregate quotient, NOT the average of individual fixed-V quotient derivatives. It cannot introduce a fixed-V source receipt by changing the target. If θ-dependent projected source/support moves, differentiate its mask/boundary separately. If a is fixed globally and no other terminal background breaks simultaneous conjugation, resulting integrated odd J can vanish; this does not make each U/tag J zero.

## Exact mask criterion

For a fixed mask or weight f(n) independent of the derivative parameter, define vector m=∫n f(n)exp(t n·Qhat)dσ and scalar Z_f=∫f(n)exp(t n·Qhat)dσ. The exact angular-score integral is proportional to
  c(a·Q) Z_f − s q0(a·m)+s(a×m)·Q.
Only the azimuthal-average plus first transverse harmonics of f are required for these jets. The two-scalar zonal reduction (m parallel Q) remains valid if f is invariant under rotations about Qhat, or more generally if the two first weighted transverse harmonics vanish. The exact original fixed terminal is a delta direction, so it generally fails even that weaker moment condition. Any further deterministic support predicate must be checked for the two weighted harmonic integrals, not assumed from gauge covariance: simultaneous setting-and-field rotations are not rotations of V_e alone conditional on fixed U/tag. For a zonal cap f=1(n·Qhat≥η), use Z_f=(e^t−e^{ηt})/(2t) with 0-limit (1−η)/2 and m=Qhat Z_f'; this is an exact accepted-mass and score pair. It does not license imposing this cap on the native proof.

A compact countercheck uses rational q0=3/5,R=4/5,Q parallel z and terminal c=3/5,s=4/5. With fixed transverse T=x, fixed masks supported on individual directions n=+x and n=−x have identical r=cq0 and body weight, but r'_x=−s q0 and +s q0 respectively. The class average J_x is zero; replacing either projection by full class erases a genuine score. A longitudinal score at the same noncentral class is nonzero, e.g. z=1 yields J_z/W=(12/25)(1−L(16/25))>0. The radial response is (12/25)(L(16/25)−1)<0. No physical measure, conditional sampler, Calendar or native fixed-terminal normalized sign is inferred.
