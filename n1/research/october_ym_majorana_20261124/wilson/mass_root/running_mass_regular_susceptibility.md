# Thermal Ward susceptibility at a prescribed running bare mass

On a cubic torus with $t/N$ in a compact subinterval of $(0,1/2)$ take the central Gaussian Ward matrix or any [regular Cartan matrix](regular_ward_hierarchy.md) where its fermion propagators exist. Uniformly in the four holonomy angles and $|m|\le1/8$, put $E_0=|\log(1+m)|$ and $d_0=m-m^2/[2(1+m)]$. For sufficiently large $N$,
$$
 c N^{-4}e^{-tE_0}\le C_{\gamma\chi}\le C N^{-4}e^{-tE_0},
 \qquad
 c(N^{-4}+m^2N^{-2})\le b-d_0\le C(N^{-4}+m^2N^{-2}),          \tag{1}
$$
where $b=C_{\gamma S}/C_{\gamma\chi}$ is the temporal fitted mass. This includes roughly periodic charged fermions near an exceptional holonomy; the singular values of an individual shifted inverse do not enter the constants.

With $A=1+m$, $u=A+w$, and $a_i=1-\cos q_i$, the exact [Wilson energy](separated_ward_refinement.md) gives
$$
 2u(\cosh E_f(q)-\cosh E_0)
       =w(A+2-A^{-1})+w^2-\sum_i a_i^2 .
$$
The [exact polynomial replay](verify_holonomy_mass_energy.py) checks this dispersion identity and the positive mass subtraction below. The right side lies between $cw$ and $Cw$ uniformly in this mass interval. Thus $E_f\ge E_0$, $E_f\ge c|q|$, and $E_f\le E_0+C|q|$ since $\cosh(E_0+s)-\cosh E_0\ge s^2/2$. Use the [nonnegative charged image weight](regular_flat_uniform_mass.md) for $q=(2\pi n+\boldsymbol\alpha)/N$, $k=N|q|$. The product of its two image denominators is at least $c\min(k,1)$ by $NE_f,NE_g\ge ck$, and $M(q)\le Ck^2/N^2$. Each of $ac,bd,ad,bc$ in that formula is at most $e^{-t E_0-c k}$, since $t\le N/2$ and the thermal gauge leg has energy $E_g\ge c|q|$. The inverse hyperbolic sines obey $\operatorname{csch}E_g+\operatorname{csch}E_f\le CN/k$. Therefore $\operatorname{Re}H(q)\le C N^{-1}(1+k)e^{-tE_0-ck}$ for nonzero spatial momentum. At spatial zero the regular magnetic source has zero curvature except for the removed harmonic. The actual central harmonic instead contributes $-\delta F_0/N^4$, which is between positive multiples of $e^{-tE_0}/N^4$ by its explicit hyperbolic-cosine ratio.

For a holonomy-independent lower bound use the single neutral mode $(2\pi/N,0,0)$. Then $x=1$ and $P=Q=1/[(1-r)(1+s)]\ge1/2$ in the image formula. Since $ac+bd-ad-bc=(a-b)(c-d)\ge0$, its two inverse-hyperbolic-sine contributions together are at least $P\,\operatorname{csch}E_g\, ac$. Here $M\ge cN^{-2}$, $\operatorname{csch}E_g\ge cN$ and $ac\ge c\,e^{-tE_0}$ by the upper energy bound at that fixed spatial label. Summing the upper shell envelope and keeping this lower mode yields the first two-sided bound of (1).

The zero-momentum subtraction obeys the exact positive identity
$$
 d_q-d_0=\frac{w^2+\sum_i a_i^2}{2u}+\frac{m^2 w}{2Au}.
$$
Its product with the neutral contribution is bounded below by $c(N^{-4}+m^2 N^{-2})N^{-4} e^{-tE_0}$ after spatial averaging, and every other term is nonnegative. The corresponding upper bound follows from the preceding shell envelope and $w\le Ck^2/N^2$. Divide by the susceptibility to obtain the second inequality of (1).

In particular at $m=-b_1 K/\log N$ with $b_1,K>0$, the unresummed susceptibility is bounded above and below by constant multiples of
$$
          N^{-4}(1-b_1K/\log N)^t,
$$
while its fitted mass differs from $m-m^2/[2(1+m)]$ by at most $C[N^{-4}+b_1^2K^2/(N^2\log^2 N)]$. An inverse susceptible denominator uniformly of order $N^4$ is consequently unavailable on this **bare** trajectory in every free flat sector, even with the exact charged holonomy shifts. The interacting signed Ward matrix at its own tuned mass requires control beyond these Gaussian matrices.
