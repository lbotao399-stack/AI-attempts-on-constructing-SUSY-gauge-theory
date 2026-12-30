# Literal Step06 unsigned blockGluino is a function of the actual fermionLinks

The author's `fermionLinks U(x,i)=U(2x+1,i) U(2x+2,i)` is defined in `Paper.Functional`. Exact `Paper.Wilson.site_twice` gives fineSite(x+i)=fineSite(x)+2i. For every finite signed fermion-lattice walk p, replace each directed step by two identical directed fine-gauge steps, denoted lift(p). Then the actual path transports satisfy

    transport(fermionLinks U,x,p)=transport(U,fineSite x,lift(p)).

Proof by path induction: for a positive step this is exactly the defining ordered product above. For a negative step from x, the lifted transport is U(fineSite x−i,i)^−1 U(fineSite x−2i,i)^−1, which is (fermionLinks U(x−i,i))^−1 because fineSite(x−i)=fineSite x−2i, i.e. the inverse reverses the order. The new endpoint is fineSite(move x s), so the suffix induction is exact. No seam modification: this is the unsigned gauge transport appearing in Step06, not the antiperiodic hopping matrix.

The exact `Transport.toCell m d` has coordinate order and a step repeated m times when d_i=±1. Therefore lift(toCell 1 d)=toCell 2 d, and `arrive_site` at d=0 gives centerSite(fineSite x)=fineSite(cellSite x 0). The literal `cellTransport` is consequently precisely

    Q_cell(V;x,y) = (1/9) Σ_{d: y=cellSite x d}
      Ad[transport(V,cellSite x 0,toCell1 d)],    V=fermionLinks(U).

The spin identity and exact same 81-site row in `blockGluino` hold entrywise. This shows that literal Q_act depends only on the original fermion gauge field V, *not* other fine links independently, and it is finite range (all paths are within the physical cell). It does not equate the unsigned Q with the signed corner average; the odd-cell AP gap proof handles the cut separately.

The exact actual gluino quadratic form on the fine fermion lattice is

    K_act(V)=overlap(cut,V)+Q_act(V)^*Q_act(V).

Once literal cell gap proved (accepted mathematical proof in packet100; native finite odd-cell and absorption lemmas) and V has small plaquette curvature, its bounded entry decay/proximity dependence follows from the exact original overlap locality and finite-range Q products. The author `Paper.Kernel.controlled_of_gap` applies directly because both the parameter and K are now on the SAME fermion lattice; no mixed gauge/fermion index parameter substitution or fictitious coarse field. This yields determinant as exp(sum bounded local site terms) and exponential inverse. On the gauge form, actual centered Q derivative is finite range in the literal fine gauge V coordinates; analogous finite-range estimates use its nonzero-radius branch and the true centered coercivity proof. No interacting effective measure or Pfaffian sign result follows solely from this linear statement.
