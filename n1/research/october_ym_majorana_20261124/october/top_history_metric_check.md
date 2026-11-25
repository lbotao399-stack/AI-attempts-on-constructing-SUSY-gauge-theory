# Sharp empty-history metric on every finite torus

For smoothing index $j\ge4$, kernel penalty $k>0$, amendment $l\ge0$ and positive side $n$, let $H$ be the original empty-history two-form metric on the real $n^4$-site torus. Its smallest eigenvalue is
$$
\lambda_{\min}(H)=\frac{1}{1+16l\sin^2\!\left(\frac{\pi\lfloor n/2\rfloor}{n}\right)}.
$$
The theorem gives the two quadratic bounds $\lambda_{\min}(H)I\le H\le I$ and a nonzero real two-form attaining the lower bound. On the one-site torus $H=I$ for every blocking history. [Lean proof](TopHistoryMetric.lean)

For a real Fourier momentum $p$ in the fundamental cube, write $q_i=e^{ip_i}-1$ for the source forward-difference symbol, and write $\sigma_2$ for exterior multiplication by $q$ on two-forms. The exterior identity gives
$$
(\sigma_2^*\sigma_2)^2=|q|^2\sigma_2^*\sigma_2,\qquad
\widehat H(p)=I-\frac{l}{1+l|q|^2}\,\sigma_2^*\sigma_2 .
$$
For $n>1$ take every grid coordinate equal to $2\pi\lfloor n/2\rfloor/n$. Then $q_2\ne0$. The entry of $\sigma_2$ with output face $\{0,1,2\}$ and input face $\{0,1\}$ is $q_2$. Applying $\sigma_2^*\sigma_2$ to that input basis two-form gives a nonzero eigenvector of eigenvalue $|q|^2$. Extending it by zero on the other momentum fibers and applying the native Fourier matrix gives a nonzero eigenfield. Its real or imaginary part is a nonzero real eigenfield because the physical matrix is real. [Source exterior identity](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FREE_KERNELS/Masks.lean#L69-L86) · [Source Fourier matrix](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/CellFourier/Circulant.lean#L63-L90)
