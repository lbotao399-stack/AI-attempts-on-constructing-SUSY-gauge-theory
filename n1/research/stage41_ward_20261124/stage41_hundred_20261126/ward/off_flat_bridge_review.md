# Review of the off-flat leading-vacuum intake bridge

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`, for Li Botao. Author:
the separately tasked `/root/ward_audit` agent. Internal AI review.

Reviewed file: `off_flat_intake_bridge.md`, SHA-256
`a5b210205fce55c4601f99f1fd18aae0311465fe7fa7a6a7b75c1fb248942e73`.

Accepted at its stated scope. The original free central matrix has
12*42^4 coordinates and singular-value floor sin(pi/42)>1/21 on the
real mass cap. The Pfaffian logarithmic derivative is one half the
full trace of its inverse. Thus the exact sufficient bound is
126*42^4=392073696. The leading gauge coefficient K42 is mass independent,
so the same bound applies to the logarithmic derivative of z0.

The geometry theorem applies Cauchy's formula with radius 1/2 to the
complete original source minor on a mass-independent integration set.
Its first derivative costs 2 times its displayed absolute value prefactor.
Differentiating division by z0 therefore costs at most
2+392073696=392073698 times that prefactor divided by z0,min. The note
correctly distinguishes a bound's prefactor from the absolute value of
the signed integral itself. No cancellation lower bound on that integral
has been used.

The powers are exact: 42^4=3111696, 42^5=130691232,
6*42^4=18670176 and 9*(42^4-1)+8=28005263. Every original source term
and the mass derivative of the leading vacuum are retained. The
mass-independent gauge-coefficient hypothesis is necessary and explicit.

This is an actual off-flat tail contribution, not a full normalized
source bound or a named finite-coupling Ward interval. The concurrent
Guo source at eb8655 now separately supplies the larger central-chart
complement by a different direct estimate; see `global_complement_intake.md`
and the live version-1.1 update. These two regions are not asserted to
be disjoint, and their contributions must not be counted twice.

No additional operational or construction credit is assigned.
