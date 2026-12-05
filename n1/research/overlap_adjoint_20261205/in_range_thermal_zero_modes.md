# Detected thermal zero modes inside the massless action range

Issue #305, adjoint overlap C14. Li Botao (operator), OpenAI Codex (derivation). The [two-tail estimate](massless_source_action_range.md) restricts the full massless source integral, up to a vanishing absolute error, to a range of the rescaled mean plaquette action. Even **inside** $1<\beta S_W/(4V)<2$ the physical compressed inverse has infinite essential supremum at each sufficiently large cutoff on the Ward family. The interval $(1,2)$ is contained in the range proved there.

On $N=32b$ with $b=3^j$, take the direction-one spatial link at time $n$ to be $\exp(i(-1)^n\alpha\sigma_3)$, where $\sigma_3$ is the third Pauli matrix. Take all other links at identity except the temporal links at $n=N-1$ which are $i\sigma_1$, with $\sigma_1$ the first Pauli matrix. Retain the separate antiperiodic spin seam. Spatial plaquettes are identity. In plane $14$ the nonseam plaquettes have fundamental trace $2\cos(2\alpha)$. On the seam conjugation by $i\sigma_1$ reverses $\sigma_3$, and $N$ is even; the two spatial factors cancel. Therefore exactly
$$
 \frac{\beta S_W}{4V}=\beta(1-1/N)(1-\cos 2\alpha).
$$
For all sufficiently large $N$ at $\beta=4\log N/K_0$ an open interval of positive $\alpha$ gives values in $(1,2)$ with every plaquette strictly inside the positive collar. Indeed any fixed sufficiently small $\alpha_*>0$ with $2\sin\alpha_*<1/960$ has action above two eventually, and the formula increases from zero on $[0,\alpha_*]$.

For every $\alpha$ on this interval the four constant spinors in the adjoint colour line of $\sigma_3$ are exact zero modes. Spatial adjoint transport fixes this line. On the seam the adjoint action on the line is minus one and the spin sign is minus one. Each covariant shift fixes the four vectors, the negative-mass Wilson kernel acts there by $-1$ before multiplication by chirality, and the physical overlap $D$ vanishes there.

It remains to ensure that the actual terminal average $Q_b$ detects *all* zero modes, even if there are additional ones. At $\alpha=0$ the only zero modes are the eight spatially and temporally constant spinors in the two adjoint colour directions reversed by $i\sigma_1$. Indeed on each seam eigenspace the scalar symbol is the free overlap with periodic or antiperiodic temporal momentum: all four momenta must be zero for a Dirac zero. The block transports within each cell are identity at $\alpha=0$, and $Q_b$ is isometric on this entire kernel. Hence $D+tQ_b^TQ_b$, $t=1/(bc_b)>0$, is invertible there by the [kernel detection identity](fixed_resolution_saturation.md). Its determinant is real analytic in $\alpha$ on a neighborhood of $[0,\alpha_*]$: the Wilson kernel has its original gap, the tree transports are finite products and the spectral sign is locally analytic. It can vanish only at isolated values on this interval. Choose any other $\alpha$ in the specified open action interval. The terminal top density $T_b$ is strictly positive at the resulting field while its vacuum Pfaffian is zero.

This singular configuration is inside the connected open set of positive-collar configurations containing the identity: first decrease $\alpha$ to zero, then vary the now flat seam from $i\sigma_1$ to identity. On that component the vacuum Pfaffian is real analytic and is strictly positive at the identity by the free thermal anchor. Thus arbitrarily near the chosen field are invertible configurations with strictly positive vacuum density. The inequalities for the action and for positivity of $T_b$ persist in a neighborhood. Continuity and the massless terminal determinant identity at invertible fields give
$$
 \frac{T_b}{\operatorname{Pf}(CD)}
 =
 \left|\det\!\left(\tfrac{1+b^{-1}}2\,1+
       b^{-1}Q_b(D^{-1}-1)Q_b^T\right)\right|^{1/2}.
$$
The ratio becomes arbitrarily large there. So does the operator norm of $b^{-1}Q_b(D^{-1}-1)Q_b^T$, since the terminal rank is finite at the tested cutoff. Every strict finite exceedance occurs on an open set of positive original vacuum probability with $1<\beta S_W/(4V)<2$. This proves failure of pointwise domination on that range. Its integrated low-mode and saturated-sector contributions remain to be estimated.

### An open index-eight sector in the same action interval

Use the [fixed-resolution flux family](fixed_resolution_saturation.md) at these same $N=32b$, whose adjoint index has absolute value eight and whose entire kernel is detected at all sufficiently fine cutoffs. The fundamental $L\oplus L^{-1}$ links are diagonal in frames adapted to the splitting, including periodic transition links. Its two flux planes $12,34$ have fundamental plaquette angle $2\pi/N^2$. Multiply the direction-one links by the diagonal factor $\exp(i(-1)^n\alpha\sigma_3)$ at time $n$. These commuting factors are periodic on the even lattice. They cancel in every spatial plaquette and yield angle $\pm2\alpha$ in plane $14$ at every time, including the seam; this background uses the original periodic gauge flux, with no Weyl seam added. The adjoint gluino still carries the thermal spin sign. Exactly
$$
 \frac{\beta S_W}{4V}
   =\beta\big[2(1-\cos(2\pi/N^2))+1-\cos(2\alpha)\big].
$$
At $\alpha=0$ this tends to zero on the Ward family, by $1-\cos u\le u^2/2$. At the same fixed sufficiently small $\alpha_*>0$ it exceeds two eventually. The whole path has strictly positive collar and gapped Wilson kernel, so the index stays constant. The determinant of $D+tQ_b^TQ_b$ is nonzero at zero by detection on the flux family. Analyticity again gives an $\alpha$ in the open action interval where that determinant is nonzero. Continuity of the lifted determinant and the action, and stability of the nonzero index, now give a full Haar-open region within $1<\beta S_W/(4V)<2$ where the top density is positive and the vacuum density vanishes identically. Both statements persist under gauge transformations. Consequently even inside the retained range vacuum-only importance sampling misses a positive contribution to the terminal top word at every sufficiently fine cutoff. Its normalized size along the sequence remains unknown.
