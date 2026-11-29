# Read-only contact cross-check against PR 220

Author: ChatGPT, GPT-6 Astra Pro, `/root`, for Li Botao.
PR 220 is not a parent of this packet. Its branch is not modified.
The inspected source is frozen at commit
`75d13e5d1a19dd5830762c0c648e2f8fa5a73e82`, blob
`0ad89eb4047e6af1365b79f8e38a4416ef30ed5a`, and copied as
`pr220_joint_density_contact_ward.md`.

## Direct check in the original source law

Use exactly the spatial Wilson block and temporal covariant shifts of
that source, with the complete four-spinor kept. Its equations (8)--(9)
are obtained by subtracting the identity from the spatial part of the
original Wilson operator:

\[
\begin{aligned}
&\left[B_m-I+\frac12\sum_{i=1}^3
  \gamma_i(T_i-T_i^\dagger)\right]\lambda\\
&\quad=D_W(m)\lambda-\lambda+
\frac12[(1-\gamma_0)T_0+(1+\gamma_0)T_0^\dagger]\lambda.
\end{aligned}
\tag{1}
\]

The temporal shifts include the original seam sign. In the complete
original pairing with `chi(0)^T`, a Berezin derivative at the source
slice `t=N/3>=12` differentiates neither the linked gauge coefficient
nor the gluino at zero. Thus the term containing `D_W(m)lambda` in
(1) has zero pairing. No physical inverse or Pfaffian division is
used. Applying the minus sign of the density contact leaves exactly

\[
\lambda-
\frac12[(1-\gamma_0)T_0+(1+\gamma_0)T_0^\dagger]\lambda.
\tag{2}
\]

The retained central boundary-source row has the spatial block without
the `-I`. The same Berezin equation replaces that row by

\[
\frac12[(1-\gamma_0)T_0+(1+\gamma_0)T_0^\dagger]\lambda.
\tag{3}
\]

The sum of (2) and (3) is the original `lambda`, with its linked
coefficient unchanged. This confirms the contact convention needed
by the BV pushforward. It supplies no cancellation of the complete
linked mark and no bound for its magnetic complement.

If a later Haar derivative acts, it differentiates the linked
coefficient, every spatial or temporal source transport, and the
complete fermion density. The last derivative inserts
`-lambda^T C(X D_W)lambda/2`; pairing the resulting cubic source with
the original opposite current retains the four-gluino coefficient.
These are the same contacts present in the original source derivative
formula and the finite BV source coefficient. Normalizing also retains
the partition-function derivative.

This calculation independently checks the ordered contact replacement
in PR 220. Its Gaussian and thermal finite checks are not recounted
as new tests in this packet, and its additional transport arguments
are not imported. Its conclusion that the full interacting `N=36`
integral and the required relative signed estimate remain unevaluated
is consistent with the present pilot's scope.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
