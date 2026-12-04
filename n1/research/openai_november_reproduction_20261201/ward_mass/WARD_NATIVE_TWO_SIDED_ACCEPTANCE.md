# Deterministic two-sided acceptance certificate for the native half-staple Gibbs update

Use the same half-staple proposal, padded certified envelope \(B\), and frozen positive row weights as WARD_NATIVE_HALF_TILT_CERTIFIED_SAMPLER. Denote \(I_H f=\int_{S^3}e^{-H(1-q_0)} f(q)d\sigma(q)\). Its actual one-step acceptance is
\[
\eta=\frac{\sum_j\lambda_j I_H|p_j|}{B Z(H/2)}.
\]
All \(p_j\) are the original signed native slice polynomials. No approximation is used in the target law, only in the directed certificate of its computational cost.

For each nonzero row choose any certified upper bound \(S_j\ge \sup_{S^3}|p_j|>0\) (e.g. the sum of absolute upper endpoints of the coefficients, in rotated quaternion coordinates). Put \(x=p_j/S_j\) and use
\[
C_m(x)=2/\pi+(4/\pi)\sum_{k=1}^m \frac{(-1)^{k+1}T_{2k}(x)}{4k^2-1}.
\]
The coefficients follow by integrating \(|\cos\theta|\cos(2k\theta)\) over one period. The resulting series is uniformly absolutely convergent on \([-1,1]\); uniqueness of Fourier coefficients gives its sum. Telescoping the tail with \(2/(4k^2-1)=1/(2k-1)-1/(2k+1)\) yields
\[
|C_m(x)-|x||\le \frac{2}{\pi(2m+1)}.
\]
A useful lower certificate starts at \(I_H(p_j^2)/S_j\), valid pointwise including zeros. Intersect that lower bound and the existing \(M_2/M_4\) bound with the new outward interval
\[
I_H|p_j|\in
S_j\left[I_H C_m(p_j/S_j)-\frac{2Z(H)}{\pi(2m+1)},\ 
I_H C_m(p_j/S_j)+\frac{2Z(H)}{\pi(2m+1)}\right].
\]
Intersect all previous refinements as desired and sum the weighted row intervals, dividing by the actual positive proposal normalizer and the padded envelope. For a nontrivial fiber this determines the exact local acceptance to any given absolute or relative *certificate* accuracy by increasing \(m\) and tightening rounding. In particular the width for row \(j\) divided by its true integral is at most \(4S_j^2 Z(H)/[\pi(2m+1)I_H(p_j^2)]\), before arithmetic rounding. This can be used to decide whether an expensive refinement is justified. Unlike signed first-moment estimation, the method cannot falsely infer zero acceptance by cancellation of opposite row signs.

Evaluate \(C_m\) through the Chebyshev recurrence with polynomial coefficients. Use rotated sphere moments with the positive exponential series for \(e^{H(1+q_0)}\) and outer factor \(e^{-2H}\); apply a geometric Taylor-tail bound when its next-term ratio is below one. One can bound the uniform tail contribution by the documented sup bound for the *whole* Chebyshev polynomial, rather than by its often enormous monomial coefficient norm. Sphere moments remain exact rational before the exponential and \(\pi\) enclosure; implement directed transcendental constants. For degree \(d_j\) the highest polynomial degree is \(2md_j\). The prior one-link Fourier/cofactor extraction can provide evaluation tapes for the underlying polynomials, but a single great circle does not recover an arbitrary polynomial in four quaternion coordinates. Recovery requires a verified unisolvent sphere scheme or the actual native bordered polynomial tape. This work gives an executable acceptance certificate once those native coefficients are available, not a measured N=36 conditional acceptance or an ambient mixing bound.

Replay passes 2,516 exact checks and uses exact reduced rational arithmetic. The signed benchmark \(p=q_1^2-q_2^2\) has zero first moment under Haar, while \(\mathbb E|p|=1/\pi\): \(q_1^2+q_2^2\) has mean \(1/2\), and the independent planar angle gives mean \(2/\pi\) for the absolute double-angle cosine. The replay validates the recurrence, the tail identity and exact enclosing intervals for this sign-canceling benchmark, with \(\pi\) canceled algebraically in the last comparison.