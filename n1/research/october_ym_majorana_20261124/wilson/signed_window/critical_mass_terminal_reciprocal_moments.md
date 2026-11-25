# Reciprocal moments of the prescribed signed terminal Wilson vacuum

Use the exact integrated-gluino density $f_N$, terminal size $q=4M^4$, and $A_N=Nu(1+N^3u^{3/2})$ of the [terminal sublevel estimate](critical_mass_terminal_sublevel.md). At arbitrary prescribed $m_N\to0$ on its logarithmic refinements, there exist constants $c_M,C_M>0$ with

$$
 \int |f_N(V)|^{-c_M\log N/A_N}\,dV\le C_M,
 \qquad \int\log^-|f_N(V)|\,dV\le C_M A_N/\log N.                   \tag{1}
$$

Here $dV$ is product probability Haar on all prescribed terminal links, and $\log^-s=\max(0,-\log s)$. In particular the sublevel tail $C_M\exp[-c_M T\log N/A_N]$ holds for every $T\ge0$, including arbitrarily deep below the additive Taylor error. Multiplying the uniform numerator bound $e^{C A_N}$ of the spatial lift by $1/|f_N(V)|$ gives the same reciprocal-moment control for the conditionally normalized complete source norm after division by that numerator bound.

**Closed one-parameter curves sampling the entire terminal group.** The true mean of $f_N$ is one, so choose $V^*$ with $|f_N(V^*)|\ge1$. For each of its $q$ links, choose independently four unit imaginary quaternions $n_1,\ldots,n_4$ uniformly on the unit two-sphere. Replace that link along a single common real parameter $\theta$ by

$$
     V(\theta)= (\cos\theta+n_1\sin\theta)\cdots
                 (\cos\theta+n_4\sin\theta)V^* .                      \tag{2}
$$

At every fixed $\theta\in[\pi/3,2\pi/3]$ the joint law of the $q$ outputs dominates $c_q dV$. Indeed the scalar part of the first pair is $\cos^2\theta-\sin^2\theta\,(n_1\cdot n_2)$, uniform on $[\cos(2\theta),1]$ because the dot product is uniform on $[-1,1]$. The law is conjugation invariant. The Haar law of the scalar coordinate $x$ has density $2\sqrt{1-x^2}/\pi$. Thus the pair law dominates $\pi/4$ times Haar restricted to the ball of group angle below $2\pi/3$. That ball has Haar mass $b>1/2$ by symmetry about $\pi/2$. The convolution of its restricted Haar measure with itself has density at least $2b-1$ everywhere, since any two translates of a set of Haar mass $b$ intersect with mass at least $2b-1$ (the ball is inverse invariant). This proves the domination for the fourfold law, and independence gives it for the full tuple. Each curve in (2) starts at the same $V^*$ and each quaternion coordinate is a trigonometric polynomial of degree at most four.

For one realization of these directions write $F(z)=f_N(V(z))$, using the complex-linear extension of the real quaternion pairing in the original signed exponential mixture to complex angle $z$. This is entire and periodic with period $2\pi$. Its modulus on $|\operatorname{Im}z|\le R$ is at most $\exp(C A_N+C_q\beta e^{4R})$ by the signed variation bound before the last kernel and the norm of each of its means. Take $R=\tfrac14\log(A_N/\beta)$, which is bounded below by $c\log N$ and tends to infinity. Thus $\log |F|\le C_q A_N$ throughout the periodic strip, while $\log |F(0)|\ge0$.

**A sublevel bound without additive error.** At a threshold $T>0$ let $E$ be the closed set where $|F(\theta)|\le e^{-T}$ within $[\pi/3,2\pi/3]$, of angular length $\ell>0$. On the horizontal cylinder define

$$
 U(z)=\ell^{-1}\int_E\log|2\sin((z-\phi)/2)|\,d\phi .              \tag{3}
$$

This potential is harmonic away from $E$ and continuous up to the slit. For continuity the negative logarithmic integral over an angular interval of length $r$ is bounded by $C r(1+|\log r|)$ uniformly as its height tends to zero; away from that interval the kernel is smooth. The measure of real $\phi$ where $|2\sin((x-\phi)/2)|\le e^{-v}$ is at most $Ce^{-v}$. Integrating $\min(1,Ce^{-v}/\ell)$ in $v$ gives $U(x)\ge-L$ on the central circle with $L=C+\log(2\pi/\ell)$. Also $U(0)\le\log 2$, and at the two heights $\pm R$ the modulus inside (3) is at least $e^{R/2}-e^{-R/2}$, hence $U\ge R/2-C_0$. The harmonic function

$$
                   H(z)=\frac{U(z)+L}{R/2-C_0+L}
$$

is at least zero on the slit and at least one on the two outer circles. The maximum principle on the cylinder slit along $E$, applied to the subharmonic $\log|F|$, gives

$$
 0\le\log|F(0)|\le-T+(C_q A_N+T)H(0),\qquad
        T(R/2-C_0-\log2)\le C_q A_N(L+\log2).
$$

If $\ell=0$ the same sublevel bound is immediate. Thus in all cases $\ell\le C_q\exp(-c_q T R/A_N)$, uniformly in the directions and at **every** $T$. Integrate first in these directions and then in $\theta$ over the fixed interval of positive length. The fourfold domination proved above yields

$$
          \Pr_{\rm Haar}\{|f_N|\le e^{-T}\}
                      \le C_q e^{-c_q T\log N/A_N}\qquad(T\ge0).      \tag{4}
$$

Integrating this tail against one, or against $s e^{sT}$ with $s$ half its exponent, proves (1). This is a statement about the actual signed density, allowing either sign and every terminal orbit, with integration against the declared reference Haar probability.
