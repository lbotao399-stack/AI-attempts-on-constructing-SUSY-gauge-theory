# Finite-aspect correction to the compact Ward root

Issue 149, Wilson–Majorana B08.3. Li Botao with OpenAI Codex. In the [compact Ward theorem, (2)–(4)](../../b08_running_domain/signal/sources/compact_ward_root.md), the fixed-period weak-coupling limit precedes the cutoff limit. For aspect ratio $\rho=t/N$ the full-probe root obeys $N^4 m_*\to-\beta_\chi(\rho)$ in those limits. At the physical aspect $\rho=1/3$, the three original root coefficients obey
$$
 672.45932<\beta_E<672.45934,\qquad
 768.94802<\beta_\chi<768.94804,\qquad
 897.76500<\beta_B<897.76502 .
$$
The [microscopic infinite-volume expression](subpole_microscopic_residue.md#bare-mass-that-cancels-the-infinite-lattice-wilsonmaxwell-residue) would give $21/(2\rho^4)=1701/2$ here. There is a unique simple crossing $\beta_\chi(\rho)=21/(2\rho^4)$ in $281/1000<\rho<282/1000$. The same difference has a strictly positive limit as $\rho\downarrow0$.

## Image sum for the first finite-aspect term

Write $d_E=1/2$, $d_\chi=3/8$ and $d_B=1/4$ for the harmonic constants in the original compact root. For $x\in2\pi\mathbb Z^3\setminus\{0\}$, $q=|x|$, put $L_x=(q^4+\sum_{i\,\mathrm{spatial\ axes}}x_i^4)/8$. The original ratio is $\sum_x L_xW_\rho(x)/(d_O+\sum_x W_\rho(x))$, with both sums over this spatial momentum grid and with weight
$$
 W_\rho(x)=\tfrac q2e^{-2\rho q}
             +\frac{q\cosh(2\rho q)}{e^{2q}-1}.
$$
This retains the complete compact gauge zero-mode contribution in $d_O$ and both thermal images from the spin and gauge propagators. For the first summand apply Poisson summation, using that the inverse Fourier transform of $e^{-a q}$ at spatial displacement $y$ is $a/[\pi^2(a^2+|y|^2)^2]$ by radial integration. Thus $q e^{-a q}/2$ has transform
$$
 \frac{3a^2-|y|^2}{2\pi^2(a^2+|y|^2)^3},\qquad a=2\rho .
$$
Its translates and their derivatives through order four converge absolutely away from the origin. Poisson summation follows by periodizing this transform and evaluating its absolutely convergent Fourier series at zero. At $y=0$ the transform gives $3/(32\pi^2\rho^4)$. In the sum weighted by $L_x$ the transform is acted on by $[(\Delta_y)^2+\sum_{i\,\mathrm{spatial\ axes}}\partial_{y_i}^4]/8$. Its value at zero is the continuum radial integral with $L_x$ averaged to $q^4/5$, because the spherical mean of $\sum_i(x_i/q)^4$ is $3/5$. The ratio to the unweighted zero image is $7!/[5\cdot3!\,(2\rho)^4]=21/(2\rho^4)$. The differentiated nonzero images are bounded by $C|y|^{-8}$ uniformly for $0<a\le1/2$.

The second summand of $W_\rho$ is even analytic in $\rho$ on $|\rho|<1$, with locally exponentially summable termwise derivatives even after multiplication by $L_x$. The nonzero images of the first summand differ from their zero-aspect values by $O(\rho^2|y|^{-6})$. Dividing the two expansions gives
$$
 \beta_O(\rho)=\frac{21}{2\rho^4}-112\pi^2
 \left[d_O-\frac1{2\pi^2}
     \sum_{\substack{y\in\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ images}}}
        |y|^{-4}
 +\sum_{\substack{x\in2\pi\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ momenta}}}
        \frac{|x|}{e^{2|x|}-1}\right]+O(\rho^2).
$$
In particular the limiting differences $\beta_\chi-\beta_E$ and $\beta_B-\beta_\chi$ as $\rho\downarrow0$ are both $14\pi^2$. The quantity in brackets is negative even at $d_E=1/2$. The squared shell lengths $1,2,3,4$ alone supply $6+3+8/9+6/16>10.26$ to the first sum. For the positive thermal sum, at maximum coordinate $k$ of the integer momentum there are $24k^2+2\le26k^2$ vectors and $6k<q<12k$. Consequently the sum is bounded by $312\sum_{k\ge1}k^3e^{-12k}/(1-e^{-12})<1/300$, using $e^3>20$ and $k^3\le8^{k-1}$. Now $2\pi^2<20$ gives the stated sign.

## Rational endpoints and the tail outside the retained cube

The [interval replay](check_compact_root_aspect.py) sums all signed spatial triples with maximum coordinate at most 24, grouping the exact multiplicities and fourth powers at equal squared radii. For $1/4\le\rho\le1/2$ the omitted shells of index $k\ge25$ cost at most $624k^3e^{-3k}$ in $\sum W_\rho$ and $13\cdot12^5k^7e^{-3k}$ in $\sum L_xW_\rho$. Indeed $W_\rho\le2q e^{-2\rho q}$, $L_x\le q^4/4$ and the shell count is as above. Each derivative costs at most a further $24k$, since $|\partial_\rho W_\rho|\le2q W_\rho$. For a bound of the form $Ck^p e^{-3k}$ the complete tail is at most $2C25^p/20^{25}$ using $(26/25)^p/20<1/2$ for $p\le8$. All four tails are included.

For the crossing, test $2\rho^4\sum_xL_xW_\rho-21(d_\chi+\sum_xW_\rho)$. The endpoint signs on $[281/1000,282/1000]$ are positive and negative, respectively. Including the indicated derivative tails gives a strictly negative derivative on all ten closed cells of width $1/10000$ covering this bracket. The coefficient for the original simultaneous $g_N^2=K/\log N$ family still requires control of the interacting ensemble.
