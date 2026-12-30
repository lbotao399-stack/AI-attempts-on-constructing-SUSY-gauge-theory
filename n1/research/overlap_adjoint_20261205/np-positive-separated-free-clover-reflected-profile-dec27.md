# Exact separated reflected bare Gaussian Fdual/O positivity beyond N3 contact geometry
27 Dec UTC. Research diagnostic, bare canonical linear curvature Gaussian, periodic gauge zero-harmonic, no coarse conditioning/physical projected field matching. Exact positivity for temporal-axis separation r=3,...,N−3 of local clover supports; valid arbitrary even/odd large periodic N. Earlier controlled N3 full noise/raw Fdual negative reflected G0 occurs at r=1 overlapping clover and nonadmitted period, not physical failure. Actual admissible period thresholds of hierarchy not inferred from this bare result; one may choose N arbitrarily large, N126 examples.

Use exact linear clover midpoint symbol F_{μν}=cμ cν(i hat pμ Aν−i hat pν Aμ), cμ=cos(pμ/2), hat pμ=2 sin(pμ/2). Curvature kills longitudinal gradient, so transverse massless covariance reduces diagonal. At temporal displacement r e3, off-plane covariance zero by odd spatial momenta; same spatial planes share C_B>0, temporal planes C_E<0. For spatial p_s define D_s=Σ_{i<3} hat p_i², u=hat p_3². Temporal scalar massive Green
 G_N(r;D)=N^-1 Σ_{p3} exp(ip3 r)/(D+u) = (λ^r+λ^{N-r})/[sqrt(D(D+4))(1−λ^N)],
 λ=2/(D+2+sqrt(D(D+4)))∈(0,1) for D>0.
Strict positive. For B=F_01, numerator c0² c1²(hat p0²+hat p1²), independent temporal, so C_B=N^-3 Σ spatial numerator G_N >0 excluding D=0 (zero numerator).
For E=F_03, numerator c0² (hat p0²+u)(1−u/4). Divide polynomial by D+u: polynomial part degree≤1 in u gives only contact at r=0,±1; remainder obtained by u=−D is c0²(hat p0²−D)(1+D/4)/(D+u), nonpositive and nonzero for other spatial momenta. For D=0 include removed total zero harmonic: polynomial (1−u/4) contact sum otherwise zero, subtract missing p3=0 constant =−1/N⁴ at r≥2. Thus
 C_E=N^-3 Σ_{D>0} c0²(hat p0²−D)(1+D/4)G_N −1/N⁴<0.
Exact sign. Clover support one edge in temporal direction; r≥3 and r≤N−3 gives disjoint supports, no coincident term. Real scalar Q=Σ color(F01 F23−F02 F13+F03 F12) reflected pseudoscalar minus sign, centered free Gram=−9 C_B C_E>0. Real chiral highest O Re combines (F01+F23)^2−(F02−F13)^2, reflected antidual signs, free Gram=12(C_B−C_E)^2>0. Factors per three adjoint colors; overall physical normalization optional. Distinct target representations and actual exact transported quotient are not inferred from raw finite clover.

N126 examples:
 r3 C_B=.0011027325918664,C_E=−.00308636339029966, r^8 Qnorm=.200969344790317, Oreal=1.38163048193658.
 r8 C_B=2.50465885094125e−5,C_E=−2.89317718086467e−5, r^8 Qnorm=.109417305893369, Oreal=.586597919059329.
 r16 C_B=1.55005980170481e−6,C_E=−1.60476640388593e−6, r^8 Qnorm=.0961529577583916,Oreal=.512970023083986.
Exact proof positivity, numerical values not claimed interval. Continuum canonical r^4 C_B=.101321..., C_E opposite; hence r^8 Qnorm=9/π⁴~.092394, Oreal=48/π⁴~.492757. No claim finite weak correction sign or actual physical Htop. 

Reproducible N³ computation:
```python
import numpy as np
for N in (12,48,126):
    p=2*np.pi*np.fft.fftfreq(N);d=4*np.sin(p/2)**2;c=np.cos(p/2)**2
    Dx,Dy,Dz=np.ix_(d,d,d);Cx,Cy,Cz=np.ix_(c,c,c)
    D=Dx+Dy+Dz;e=np.sqrt(D*(D+4));lam=2/(D+2+e)
    for r in (3,4,8,16):
        if r>=N-2:continue
        den=e*(1-lam**N);G=np.divide(lam**r+lam**(N-r),den,out=np.zeros_like(D),where=den>0)
        CB=np.sum(Cx*Cy*(Dx+Dy)*G)/N**3
        CE=np.sum(Cx*(Dx-D)*(1+D/4)*G)/N**3-1/N**4
        print(N,r,CB,CE,-9*CB*CE*r**8,12*(CB-CE)**2*r**8)
        assert CB>0 and CE<0
```
This establishes a positive separated free detecting pair without small period contact artifact. To use as physical local derivative-profile comparator choose actual smooth support smears concentrated around these positions, whose bare free positivity follows continuity. Actual transporting same normalized source to selected local low quotient remains a separate inherited theorem. No physical Htop grade4 conclusion.

Signed Dot independent native finite-jet lane.

Independent same-family finite check: the explicit scalar Green sums were separately implemented without NumPy, using direct loops over all N³ spatial momenta. For N=126 at r=3,8,16, all six displayed Q/O scaled norms agree to relative error below 1e-10; both exact signs hold on every tested nonoverlapping pair. This confirms the finite bare calculation, not the stationary interacting estimate.
