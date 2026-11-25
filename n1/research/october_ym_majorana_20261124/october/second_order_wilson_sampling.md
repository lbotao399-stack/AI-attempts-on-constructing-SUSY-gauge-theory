# Quadratic mesh error for the original three transverse modes

For a color $i$ and a side $n\ge4$, `transverseMode` evaluates the normalized Hessian on two plane waves of opposite momenta with common polarization $1$. Exchanging the two arguments of the analytic Hessian gives

$$
\mathrm{shop}_n F_{(1,i),(1,i)}(-p)=\mathrm{shop}_n F_{(1,i),(1,i)}(p),\qquad
p=j(2\pi/n)e_0,\quad j\in\mathbb Z.
$$

Here $e_0$ is the source's zeroth coordinate direction. The complex equality holds on the finite periodic momentum mesh, including its Nyquist point. Choose the real external profile $f(t)=\operatorname{Re}\mathrm{shop}_n F_{(1,i),(1,i)}(t e_0)$ and the mesh spacing $h=2\pi/n$. Its even part $g(t)=(f(t)+f(-t))/2$ satisfies

$$
g(jh)=f(jh)\quad(j=0,1,2),\qquad g''(0)=f''(0),\qquad g'''(0)=0.
$$

For $|f^{(4)}|\le M$, the function $Mt^4/24+g''(0)t^2/2-g(t)$ has nonnegative second derivative on $t\ge0$. Its second and third derivatives vanish at zero and its fourth derivative is nonnegative. Apply the same argument to $-g$. The midpoint inequality on $[0,2h]$ gives

$$
\left|\frac{f(2h)-2f(h)+f(0)}{h^2}-f''(0)\right|
\le \frac{2^4-2}{4!}Mh^2=\frac7{12}Mh^2.
$$

The polynomial $f(t)=t^4$ gives equality. The three-mode coefficient in the determinant contains the additional Taylor factor $1/2$. The joint analytic strip of width $\sigma$ and height $C$ gives $M=1024C/\sigma^4$ by the fourth Cauchy estimate on the norm-one physical momentum map. The external error is therefore at most $(3584/3)(C/\sigma^4)(\pi/n)^2$.

For the internal momentum integral, pair a translated finite grid with the grid translated by the opposite shift. Product Haar reflection preserves the normalized integral. Each shift has a centered representative $y$ in physical radians with $\|y\|_\infty\le\pi/n$. For the source's half external second derivative `strolls`,

$$
\|\mathrm{strolls}(x+y)+\mathrm{strolls}(x-y)-2\mathrm{strolls}(x)\|
\le (1024C/\sigma^4)\|y\|_\infty^2.
$$

The two first-order terms cancel. Averaging the paired samples gives the internal error $(512C/\sigma^4)(\pi/n)^2$. Thus the error relative to the source's cell coefficient `alphaPay` is at most

$$
\left(\frac{3584}{3}+512\right)\frac{C}{\sigma^4}\left(\frac{\pi}{n}\right)^2
=\frac{5120}{3}\frac{C}{\sigma^4}\left(\frac{\pi}{n}\right)^2.
$$

For the original Wilson top paths, the two-leg trace bound $C=K/\mu^4$ and strip width $b\mu$ give $(5120\pi^2K/(3b^4))/(n^2\mu^8)$. At the last block $L=\mu^{-1}$ on the actual fine side $n$, this is $(5120\pi^2K/(3b^4))L^8/n^2$.

On the actual schedule, $n=\mathrm{period}(k)L\exp(\mathrm{scale}(s))$. Hence

$$
\frac{L^8}{n^2}=\frac{L^6\exp(-2\mathrm{scale}(s))}{\mathrm{period}(k)^2}.
$$

The gentle schedule gives $6\log L\le\mathrm{scale}(s)/2$ eventually, uniformly in $k$. Thus the last right side is at most $\exp(-3\mathrm{scale}(s)/2)/\mathrm{period}(k)^2$. At each fixed cutoff $s$, the coefficient `alphaPay` agrees with the original row limit by uniqueness. One constant applies to all runs of the gauge group and all color sequences. This computation uses the startup vector and ghost determinant.
