# Time dependence of the Wilson Ward displacement and its short-distance coefficient

Use the full unsplit thermal Ward condition at integer separation $t$ on the sufficiently weak tori of the [massive determinant theorem](critical_mass_weak_torus_full_determinant.md). Write $\theta=t/N$ and let $m_{*,N,t}$ be its simple bare zero. For every $0<\eta<1/2$ one can choose the weak-coupling thresholds so that

$$
 \sup_{\substack{\eta N\le t\le(1-\eta)N\\t\ \mathrm{integer},\;2t\ne N}}
 \big|N^4m_{*,N,t}+A(t/N)\big|\longrightarrow0,                     \tag{1}
$$

where $A(\theta)>0$ is the following explicit ratio. For $k\in\mathbb Z^3\setminus\{0\}$ put $q=2\pi k$, $r=|q|$ and use the original [signed mass-column weights](critical_mass_weak_torus_explicit_coefficient.md)

$$
 C_{2,k}(\theta,0)=2r\frac{\cosh[(1-2\theta)r]}{\sinh r},\qquad
 C_2(\theta,0)=\frac32+\sum_{\substack{k\ne0\\\mathrm{spatial\ Fourier\ modes}}} C_{2,k}(\theta,0).
$$

Then

$$
 A(\theta)=\frac{\displaystyle\sum_{\substack{k\ne0\\\mathrm{spatial\ Fourier\ modes}}}
    (r^4+\sum_{i\;\mathrm{spatial\ axes}}q_i^4)\,C_{2,k}(\theta,0)}
                   {8C_2(\theta,0)},\qquad
 \lim_{\theta\downarrow0}\theta^4A(\theta)=\frac{21}{2}.              \tag{2}
$$

By reflection the same endpoint coefficient holds with $1-\theta$ near one. The positive continuous value $A(1/2)$ is the limit from neighboring integer times. On an exact even-lattice midpoint the original fit is singular.

**Uniformity at the closest antipodal times.** Use the superscript $0$ for the finite-volume weak columns divided by $g^2$ and put $u=1/2-\theta$. At zero bare mass, the [exact scalar Wilson residue](critical_mass_weak_torus_displacement.md) and its summable image estimates with one interpolated time derivative hold throughout this compact interior time interval. The extra derivative costs a fixed polynomial in the spatial momentum, as in the massive determinant proof. They give $N^8 s_2^0\to-A C_2$ uniformly and $N^8\tau_2^0,N^7c_1^0=O(1)$. In addition $N^5s_1^0/u\to0$ and $N^5\tau_1^0/u\to\partial_\theta C_2/(2u)$ uniformly over all actual nonzero $u$. For the last two convergences take the odd part of the continuous interpolation and integrate its first derivative between the midpoint and the observation time. The same argument gives $N^7c_1^0/u=O(1)$ since that projected scalar residue is odd. The exact integer parity and the uniform divided determinant lower are those of the massive theorem.

In the numerator $N^{13}(s_2^0\tau_1^0-s_1^0\tau_2^0)/u$ the second term tends to zero and the first tends uniformly to $-AC_2\partial_\theta C_2/(2u)$. The denominator $N^9(c_1^0\tau_2^0-c_2^0\tau_1^0)/u$ tends to $-C_2\partial_\theta C_2/(2u)$, bounded below by a positive constant on the whole interval including the midpoint extension. Hence $N^4\mathfrak m_{N,t}^0(0)\to A(t/N)$ in the uniform difference sense. At each fixed $N$ decrease the interacting thresholds until all six signed columns divided by $g^2$, in their ordinary $N^4,N^5$ scalings, differ from the corresponding weak columns by at most $N^{-6}$. This still makes the products agree after the extra scalar factor $N^3$ and division by $|u|\ge1/(2N)$. The uniform unit limiting mass derivative of the actual estimator and its unique simple zero then give (1).

**Endpoint coefficient.** In (2) one has exactly

$$
 C_{2,k}(\theta,0)=2r\,
     \frac{e^{-2\theta r}+e^{-2(1-\theta)r}}{1-e^{-2r}} .
$$

For $0<\theta<1/4$, subtracting $2r e^{-2\theta r}$ leaves a sum bounded independently of $\theta$, also after multiplying by $r^4+\sum_iq_i^4$. Indeed $r\ge2\pi$ and the pointwise remainder is at most $Cr e^{-3r/2}$. Dilation to spatial momenta $x=2\pi\theta k$ turns the denominator times $\theta^4$ and its weighted numerator times $\theta^8$ into Riemann sums. Their exponentially decreasing polynomial integrands admit uniform tails by summing over concentric integer shells in the rescaled mesh. Angular integration gives $\int_{S^2}\omega_i^4\,d\omega=4\pi/5$ for each spatial axis, by integrating $\cos^4\phi$ with area element $\sin\phi\,d\phi\,d\varphi$. Sending $\theta\downarrow0$ in the ratio therefore gives

$$
 \lim_{\theta\downarrow0}\theta^4 A(\theta)
 =\frac{1+3/5}{8}
       \frac{\int_0^\infty x^7e^{-2x}\,dx}{\int_0^\infty x^3e^{-2x}\,dx}
 =\frac15\frac{7!}{3!\,2^4}=\frac{21}{2}.
$$

In particular an actual simultaneous sequence follows by diagonal choice: choose $\theta_j=1/(j+3)$, then arbitrarily large increasing $N_j$ divisible by $j+3$ so that the weak displacement error in (1) is at most $1/j$ there, and choose any positive couplings within the corresponding thresholds. With $t_j=N_j/(j+3)\to\infty$ this gives $t_j/N_j\to0$ and $t_j^4m_{*,N_j,t_j}\to-21/2$. Equation (1) is uniform on compact interior time intervals. The endpoint evaluation uses the indicated iterated or diagonal limit.
