# Exact nondegenerate FREE typed detector block by real on-shell amplitudes

This supplies the finite free detector complement explicitly for the previously reviewed two-dimensional relative scalar chamber at weight 17/2 and the corresponding one-dimensional three-b chamber at weight 8. It is a free physical Wick/Fock check, not a measured interacting Gram or a high physical null-rank theorem. Use the exact relative chamber/color/fermion identities already reviewed, the native-to-LLC field conventions, and the original actual free Maxwell/Majorana covariance of Short (5), Lemma3(d), with the proper reflected spin phases.

## 1. Real positive-energy one-particle symbols

After the standard reflection to the free physical massless Fock representation, a future-null momentum is \(p_{\alpha\dot a}=\mu_\alpha\bar\mu_{\dot a}\), with \(\bar\mu\) the conjugate spinor on real momenta. Maxwell/Bianchi equation at this momentum restricts the self-dual spinor curvature to \(F_{\alpha\beta}(p)\) proportional to \(\mu_\alpha\mu_\beta\): contraction by \(\mu^\alpha\) annihilates it, and symmetry fixes the one-dimensional kernel. Similarly the right-handed free Weyl symbol is proportional to \(\bar\mu_{\dot a}\). Both proportionality factors are genuine nonzero one-particle amplitudes of the free covariance; fix them in a common polarization convention. The holomorphic derivative \(\partial_{+\dot a}\) acts by \(i\mu_+\bar\mu_{\dot a}\). The LLC dictionary uses \(b\) the highest self-dual curvature and \(c_{\dot a}=\partial_{+\dot a}c\) proportional to that Weyl spinor, with one further derivative for \(c_{\dot a\dot b}\). Thus the raw free representatives on the relative chamber have these on-shell symbols, up to fixed nonzero field/derivative phases common to each chamber.

The basic fact used for the Gram is elementary from the actual free Euclidean propagators: for positive time the scalar Fourier \(p_4\) integral of \((p_4^2+|\mathbf p|^2)^{-1}\) gives \(\exp(-|\mathbf p|\tau)/(2|\mathbf p|)\); the spin and curvature numerators are its literal derivatives and on the massless pole give the corresponding one-particle spinor amplitudes. With the genuine OS reflected adjoints their physical one-particle norms are positive. The free ordered Wick norm of a finite local Wick polynomial is then the integral of the squared symmetrized/antisymmetrized on-shell tensor amplitude against the product of positive massless measures and the squared Laplace-Fourier smear in total momentum. This follows directly by Wick pairing the two reflected words; boson permutations and fermion exterior signs are the same as the projected on-shell tensor. No actual interacting detector norm or arbitrary continuation of gauge-fixed potentials is used.

## 2. Two-curvature/one-spin relative chamber

Use the audited basis (all dotted contractions literal)
\[
 T_1=\epsilon_{ABC}b_{A,a}b_{B,bc}c_{C,d}\epsilon^{ab}\epsilon^{cd},
 \qquad
 T_2=\epsilon_{ABC}b_A b_{B,ab}c_C^{ab}.
\]
Take the two boson external colors 1 and 2 with real spinors \(\alpha,\beta\), and the odd external color 3 with real \(\gamma\). Denote \([u v]=u_1 v_2-u_2 v_1\). Removing the common nonzero factors of the two highest curvature polarizations, odd basic spin polarization and \(i^3\) from the three additional derivatives gives the ordered color amplitudes
\[
 \begin{aligned}
 A_1(\alpha,\beta,\gamma)
   &=\alpha_1\beta_1^2[\alpha\beta][\beta\gamma]
      -\beta_1\alpha_1^2[\beta\alpha][\alpha\gamma],\\
 A_2(\alpha,\beta,\gamma)
   &=\beta_1^2\gamma_1[\beta\gamma]^2
      -\alpha_1^2\gamma_1[\alpha\gamma]^2 .
 \end{aligned}
\]
The second term in each is the exchanged boson allocation and has minus from \(\epsilon_{BAC}\); the fields commute in this exchange so there is no additional odd sign. The two raised dotted indices of \(c^{ab}\) give the product of the two same alternating contractions, i.e. the square bracket, and one additional holomorphic derivative on that spin leg gives \(\gamma_1\). Any overall convention of raising both epsilon signs or field normalization multiplies each nonzero basis vector by its fixed scalar, not the rank.

Take real spinors \(\alpha=(1,0)\), \(\beta=(1,1)\); for the spin leg choose \(\gamma^{(1)}=(1,0)\), \(\gamma^{(2)}=(2,3)\). They define legitimate real future-null nonzero momenta by choosing the conjugate spinor equal to the same real vector. Both boson highest polarizations are nonzero; the odd spin polarization is nonzero. The integer matrix from the two choices is exactly
\[
                  \begin{pmatrix}-1&1\\ 4&-16\end{pmatrix},
                  \qquad\det=12 .
\]
Thus the on-shell polynomials of \(T_1,T_2\) are independent in the actual free Fock sector. This tests the physical on-shell quotient rather than just a formal relative jet enumeration. In particular no total-derivative quotient was imposed: the two real momentum choices deliberately change the nonzero total momentum.

## 3. Three-curvature chamber

For the audited \(T=\epsilon_{ABC} b_A b_{B,a}b_C{}^a\), three external bosons of colors 1,2,3 with real spinors \(\alpha,\beta,\gamma\) give, after removing the common nonzero \(b\) polarization factors and \(i^2\),
\[
  A(\alpha,\beta,\gamma)
        =2\big(\beta_1\gamma_1[\beta\gamma]
              +\gamma_1\alpha_1[\gamma\alpha]
              +\alpha_1\beta_1[\alpha\beta]\big).
\]
Indeed the two derivative placements for each undifferentiated color have the same sign after the epsilon color and bracket swaps. At \((1,0),(1,1),(2,3)\) this gives −6, nonzero. Both chamber checks are reproduced by the exact BigInt checker supplied with this note (including exchanged color/momentum signs).

## 4. Actual fixed FREE separating smears and limitations

Choose smooth compact real profiles near a small ball at positive Euclidean time and their reflected partners, with spatial support sufficiently narrow that the cosine of the Fourier phase stays positive near each of the above finite total momenta (choose a common such profile). Their Laplace-Fourier transforms are then nonzero on neighborhoods of those choices. For any nonzero combination of the two basis fields, at least one on-shell amplitude at the displayed real configurations is nonzero; by continuity it remains so on an open region of the product positive massless measure. The positive Wick/Fock norm integral is therefore strictly positive for that combination. The same argument holds for T. By compactness of the unit coefficient sphere, the reflected FREE Gram of this finite chamber has a positive minimum eigenvalue, for one fixed admissible family of separated reflection smears. Equivalently these detectors furnish a fixed finite inverse on the relevant free projected chamber. No point insertions or interacting field energies enter this argument.

This proves a nondegenerate free detector block for the *already specified* \(P_3\) relative scalar chambers after their exact spin/charge/color projection. If an actual physical receiver is not restricted to this chamber, its other free-nonnull coordinates must be separated by the original full free tests; this result is not a rank computation of all high physical null directions. The exact original detector realization is a finite raw t roster of these literal gauge-invariant derivative words plus reflection/profile completion; its actual C marked Gram response and engineering, output projection, same-physical source and grade-one norm remain binding in the two-scale extraction lemma. The genuine actual \(\widetilde L\) is not set equal to this free matrix. Ordinary and physical marked coefficients, raw Q2 or any grade are not claimed.
