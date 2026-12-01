# Endpoint-local holonomy surgery: what fast positivity actually preserves

At fixed original compact gauge history, use the AP seam representation of the physical Gauss trace. Varying the site holonomies only at sites \(x,y\) of a two-endpoint charge projection changes only the corresponding temporal seam links. This assertion is made after the exact change of Haar variables to put the holonomies on the temporal seam; the spatial Wilson action is unchanged, while adjacent temporal plaquettes also change and retain their literal action. For the sea Pfaffian each changed link affects just the two original Wilson hops, with the original temporal projectors and seam signs. Their combined Dirac rank is at most twelve per link (two oriented blocks of spin rank two times the three adjoint colors). Thus all such variation of the original skew matrix \(A=C_fD_m\) is of the form \(P_S^T \Delta_S P_S\), with endpoint support \(S\) and rank bounded independent of the volume. No support truncation is made.

Away from an exact zero of \(A\), along any chosen path of these endpoint holonomies, the determinant lemma gives
\[
 \left(\frac{\operatorname{Pf}(A+P_S^T\Delta_S P_S)}
       {\operatorname{Pf}(A)}\right)^2
   =\det\!\left(I+\Delta_S(P_S A^{-1}P_S^T)\right).
\]
If \(R_S=P_S A^{-1}P_S^T\) and \(\sup\|\Delta_S R_S\|\le\eta<1\) along that path, the actual real sea sign is inherited from the initial field. With the original continuous orientation the positive ratio's log has modulus at most \(r[-\log(1-\eta)]/2\), \(r\) the support dimension (or an upper bound on the nonzero determinant spectrum's multiplicity). This follows from the uniformly convergent local trace-log and \(|\operatorname{Tr}X^k|\le r\|X\|^k\), not the global minimum singular value alone. The pointwise sufficient condition is thus an **endpoint-compressed physical inverse**, and can fail near a signed terminal crossing even if every fast pivot is positive. At a zero, the undecided sign and all source polynomials are still directly defined by the finite Pfaffian/cofactor expansion; the displayed ratio is not used there.

In the fixed \(\Re D_{EE}\)-gapped coordinate decomposition, the same statement can be expressed entirely on the terminal space. If the seam endpoints being varied are among the eliminated sites, the terminal variation is
\[
 \Delta S_R
 =D_{RE}(D_{EE}+\Delta_{EE})^{-1}\Delta_{EE}
                D_{EE}^{-1}D_{ER}.
\]
It has the same finite-rank bound and exponential legs with original fast gap margins. The eliminated factor is real positive at both ends. When some endpoints are retained, split the exact Schur formula instead of omitting the direct or mixed blocks. Hence the sea sign in this surgery is precisely the terminal sign on each history: it cannot be removed by declaring the eliminated factor positive. The same normalized source-complete factorization keeps the original direct and mixed cofactors. A Ward current insertion is not a positive observable in this Pfaffian sense, and the bound for the vacuum pivot is not a bound for an arbitrary marked cofactor.

For each *fixed exterior* for which the entire endpoint-holonomy path has stable sea sign, one may bound the absolute charged-to-neutral conditional integral by the dimension of the character, using the identical positive Wilson weight and the common sea sign. This does not permit averaging these conditional ratios against the **signed** exterior term. In particular, even if every exterior individually has stable endpoint sign, different exteriors can have different signs. The physical numerator for a charged projection can reweight them differently. A same-history estimate must control the exact connected marked difference after restoring the exterior integration, or supply a common conditional scalar ratio independent of the sign-carrying terminal history, neither of which follows from accretivity. This local criterion is an available hypothesis, not an established pole-scale comparison.
