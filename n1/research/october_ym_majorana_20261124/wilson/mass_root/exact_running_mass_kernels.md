# Exact original Wilson kernels at every prescribed negative running mass

OpenAI Codex. On any cubic $N^4$ lattice with $N\ge3$ and the original antiperiodic gluino time, fix $0<\delta<2$. At the original mass $m=-\delta$ the following single compact background has at least four exact spin-color zero coordinates, hence at least two zero singular pairs. Choose $0<\alpha<\pi$ with $1-\cos\alpha=\delta$. On each link in direction $0,1,2,3$, respectively, take the constant fundamental matrices
$$
 e^{-i\pi\sigma_3/(2N)},\qquad
 e^{-i\alpha\sigma_1/2},\qquad
 e^{-i\alpha\sigma_2/2},\qquad I .
$$

**Two charged thermal fibers.** For the real adjoint basis $e_x,e_y,e_z$, the adjoint generators act by $J_j v=e_j\times v$. The circular color $e_+=(e_x+i e_y)/\sqrt2$ obeys $J_3e_+=-i e_+$. In the allowed thermal Fourier mode $k_0=\pi/N$, with all spatial momenta zero, the temporal shift is therefore exactly the identity on $e_+$. In direction $j=1,2$ the symmetric part of the spatial adjoint rotation is $I-(1-\cos\alpha)(I-e_je_j^T)$, and its skew part is $\sin\alpha\,J_j$. The sum of the two Wilson real contributions on $e_+$ is $\delta e_+$. Moreover $J_1e_+=ie_z/\sqrt2$ and $J_2e_+=-e_z/\sqrt2$, whence
$$
 D_W(-\delta)(\psi\otimes e_+)
    = (\sin\alpha/\sqrt2)(i\gamma_1-\gamma_2)\psi\otimes e_z .
$$
The kernel condition is $\gamma_1\gamma_2\psi=i\psi$. This eigenspace has complex dimension two because the spin bivector squares to $-I$ and has trace zero. In the inverse thermal momentum $-\pi/N$ use $e_-=(e_x-i e_y)/\sqrt2$ and the opposite spin-bivector eigenvalue, giving two further independent coordinates. The four spinors are uniform in local squared amplitude $1/N^4$ after unit normalization. The same subspaces are annihilated by $D_W(-\delta)^\dagger$ since the Wilson real and skew terms vanish separately after the mass is included. Holding these links fixed and varying $m$ shifts their block by $m+\delta$ times the identity; in particular the oriented Pfaffian has a factor $(m+\delta)^2$. This assertion allows additional zeros in the complementary block. The [exact four-spin and three-color replay](verify_exact_running_mass_kernels.py) evaluates the original forward and backward shifts at rational bare mass.

The fundamental commutator chord of rotations about orthogonal axes with angles $u,v$ is $2|\sin(u/2)\sin(v/2)|$. Thus the $12$ plaquette has chord $\delta$, the $01$ and $02$ plaquettes have chord $2\sin(\pi/(2N))\sqrt{\delta/2}$, and all other plaquettes are identity. The true Wilson action is
$$
 S_W=N^4\left[2\delta^2+8\delta\sin^2(\pi/(2N))\right] .
$$
At any stated negative physical bare mass $\delta=bK/\log N$ with $g_N^2=K/\log N$, every link and plaquette tends uniformly to identity and $S_W/g_N^2$ lies between positive constants times $N^4/\log N$. For each finite $N$, continuity gives an open set with both initial singular pairs below any prescribed positive tolerance. The exact zero survives as an upper bound $p=2/(3^j-1)$ on both pairs after the actual terminal pin, since its operator norm is $p$ at every history. At fixed terminal physical resolution this is bounded by $C/N$. For integrated physical expectations the original complete minors remain the correct polynomial weights through this zero set. The construction proves that a deterministic lower singular gap cannot hold, including on a tube requiring only uniformly small fine plaquette or link chords at the stated running mass.
