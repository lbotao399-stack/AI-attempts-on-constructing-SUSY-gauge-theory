# A strictly local mass subtraction and its equation-of-motion contact

On the same [native physical source functional](physical_shell_legendre_mass.md) choose a finite family of real spin-independent smooth local rows $B$ at cell centers. They can be normalized radial transports of disjoint interior bumps; disjoint supports and isometric parallel transport then give $BB^\dagger=I$ on their rows for every gauge field. One may include such a row at every site at the chosen spatial and temporal resolution. Use the positive-chirality row $A=P_+B$ and the partner row $\gamma_0 A\not D/\mu$ for a fixed nonzero physical subtraction scale $\mu$. The derivative is well-defined as the bounded smearing row obtained by differentiating the smooth adjoint test. Both rows are local and gauge covariant. Additional original source rows of either chirality remain available independently in the full generating polynomial.

For the original nonzero real mass, put
$$
 X=\left\langle A(m^2+|\not D|^2)^{-1}A^\dagger\right\rangle_m,\qquad
 Y=\mu^{-2}\left\langle A|\not D|^2(m^2+|\not D|^2)^{-1}A^\dagger
                                                      \right\rangle_m .
$$
The same charge transpose as in the shell proof makes the two-row integrated connected covariance and its partial Legendre quadratic coefficient
$$
 G=\begin{pmatrix}mX&-\mu Y\\ \mu Y&mY\end{pmatrix},
 \qquad \Gamma=G^{-1}.
$$
At finite cutoff $Y>0$: any open set of invertible admissible backgrounds gives a strictly positive contribution on every nonzero retained row, and such a set exists for either native action. Also $X>0$. For $m\ne0$ the Hermitian part of $G/m$ is strictly positive and hence $G$ is invertible. Identifying the two row spaces by $\gamma_0$ as above, the upper-right block of $\Gamma G=I$ gives the exact identity
$$
                         \mu\Gamma_{++}=m\Gamma_{+-}.
$$
The block $\Gamma_{+-}$ is invertible: the elementary Schur inversion for $m\ne0$ gives $\Gamma_{+-}=(\mu/m)\Gamma_{++}$ and $\Gamma_{++}^{-1}=m X+(\mu^2/m)Y$. The local subtraction using the scalar-to-mixed blocks therefore yields $mI$ with no multiplicative error at any nonzero mass.

At zero bare mass the two-source coefficients on singular backgrounds vanish, since at least four independent gluino zero modes would require saturation. On invertible backgrounds the same-chirality propagators are zero, and the mixed contraction is exactly $\mp AA^\dagger/\mu$. Thus on the full actual vacuum measure
$$
 G_0=\frac1\mu
 \begin{pmatrix}0&-AA^\dagger\\AA^\dagger&0\end{pmatrix}.
$$
This gives a uniformly invertible on-site quadratic transform on the normalized disjoint rows and fixes the zero subtraction by continuity. All spectator and higher terms of the original generating polynomial can be carried in the partial Legendre transform; zero-mode-saturating four-field terms need not vanish.

The mixed two-point kernel in this strictly local prescription is a contact at zero mass: $\not D^{-1}\not D=I$ on invertible backgrounds, and disjoint source supports give zero. In the free field the derivative row has a zero at physical momentum zero. Its right-handed field is an equation-of-motion descendant and cannot be inverted on the massless shell to recover the original right-handed field. The exact equality with the bare parameter therefore supplies a local contact normalization; identifying the mass coefficient of a quasilocal effective action for **both original** physical chiralities requires information beyond it.

## A local row preserving both original chiralities on shell

On the cubic native torus with the entire gauge integral use a single isotropic normalized physical row $B$ at the marked site, $BB^\dagger=I$. Replace the negative row above by $P_- B+\gamma_0A\not D/\mu$, with $P_-=I-P_+$. This leaves its original physical chirality in the field. At zero mass its extra equation-of-motion row changes only coincident contacts with other original gluino rows: the exact unnormalized Berezin differentiation contracts it solely with the spectator variations on its support. The identity holds with the full polynomial at zero modes. Thus at $m=0$ the new fields reproduce the original fields in every correlation at mutually disjoint supports (including other physical insertions with disjoint fermionic supports). At flat links the new row agrees with the original at physical momentum zero.

The original one-site stripped two-point matrix is $m x(m) I$, where
$$
        x(m)I=\left\langle B(m^2+|\not D|^2)^{-1}B^\dagger\right\rangle_m
              \qquad(m\ne0).
$$
For the one-site scalar statements one uses the ordinary spin symmetries of the gauge integral **before** changing either row. Global color rotations give color identity; permutations of the four coordinate axes force the invariant Clifford elements to be a scalar and a possible sum of the four gamma matrices. Transposing with $C$ removes the vector for each of the original one-site response matrices. Chirality removes the Dirac-odd part of the diagonal trace. This is the same [spin argument as the cubic vacuum calculation, §4](../../../../physical_block_fluctuations.md). The normalized radial row preserves these permutations. One has $x>0$ and $0<m^2x<1$ from the positive resolvent and an open set of invertible backgrounds.

Put $y=(1-m^2x)/\mu^2$. In the paired frames the new two-point matrix, scalar on the remaining spin-color space, is
$$
  G=\begin{pmatrix}mx&-\mu y\\\mu y&m(x+y)\end{pmatrix}.
$$
For the cross-terms use $\not D(\not D+m)^{-1}=I-m(\not D+m)^{-1}$ and the zero mixed-chirality block of the original one-site covariance. The local original physical covariance is analytic and odd at zero at fixed cutoff, hence $x$ has a finite limit there. Consequently $G_0$ is the same uniformly invertible contact matrix as above. The scalar-to-kinetic subtraction from the trace of the two actual chiral diagonal blocks of $\Gamma=G^{-1}$ now gives
$$
  m_{\rm loc}=\mu\frac{\Gamma_{++}+\Gamma_{--}}{2\Gamma_{+-}},
  \qquad
  m_{\rm loc}(0)=0,\qquad
  \frac{m_{\rm loc}(m)}{m}
       =\frac12+\frac{\mu^2 x(m)}{1-m^2 x(m)}>\frac12 .
$$
This local interacting subtraction has a unique zero at each cutoff while preserving separated on-shell source data at zero mass. Its scalar includes the original susceptibility $x(m)$ and has no uniform upper bound from this calculation. It is the coefficient of a **one-site partial** physical Legendre transform with other original sources retained. Near zero mass $G_0^{-1}$ has norm exactly $\mu$ on normalized rows. Replacing the other source variables by independent fields of a common quasilocal all-site action requires control of their joint inverse and higher connected kernels.
