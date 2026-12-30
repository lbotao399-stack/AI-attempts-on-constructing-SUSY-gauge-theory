# Exact degree-five and degree-six stationary value coefficients

Research-only algebra check on the unchanged stationary branch. Write the quadratic part after its exact linear solution v as S2(v+u)=S2(v)+u^T H u/2; P_n are the homogeneous higher Taylor components, including all prescribed external-field dependence. At the fixed linear v put f_n=∂_x P_n(v), H_n=∂²_x P_n(v), T_3=∂³_x P_3(v). The corrections u_k have total external degree k.

The exact stationarity recursion gives u_2=−H^{-1}f_3, g_3=f_4+H_3 u_2, u_3=−H^{-1}g_3. Substitution in the stationary value yields
```
A5 = P5(v) + f4·u2 + (u2^T H3 u2)/2
A6 = P6(v) + f5·u2 + (u2^T H4 u2)/2
     + T3[u2,u2,u2]/6 − (g3^T H^{-1} g3)/2.
```
At degree5 terms linear in u3 from S2 and P3 cancel by H u2+f3=0. At degree6 the same cancellation eliminates terms linear in u4; the remaining u3 terms combine as u3^T H u3/2+g3·u3=−g3^T H^{-1}g3/2. All terms explicitly include B dependence through the same P_n. This is the finite exact value identity, not a calculation of the actual lattice donor itself.

Independent rational check: 100 dense random homogeneous polynomial families P3 through P6 in two internal variables and one external parameter, Hessian [[3,1],[1,2]], rational v=(2/3,−3/4) times external parameter. Exact rational series stationary solve through u5, followed by full direct polynomial substitution, agreed on u2,u3,A5,A6: 400 comparisons passed. This finite algebra audit is not evidence of uniform rooted propagation, actual E/z or physical nonperturbative coefficient.

If the original retained action excludes independent P5/P6 high curvature rows, their contributions stay in its actual residual E, with precise additive compensation. A degree-d added row R_d changes the stationary slice by O(B^{d−1}); through degree6 for d≥5 the value change is R_d(V_old(B),B), with first variation of the old objective zero and second-order difference O(B^{2d−2}). In particular a degree5 residual contributes R5(v,B) at degree5 and ∂_x R5(v,B)·u2 at degree6, plus any explicit B dependence in that polynomial. The shifted mean itself cannot be substituted into the actual marked Gaussian integrals without the corresponding compensation.

For the linked physical grade-four target, the existing slow bound on the fitted scalar shift Δ is not enough: a covariance response g² Δ may dominate g⁴. An actual same-history normalized read to order four must either retain this signed drift or bound it at the necessary rate, after including the exact actual E, noise, occupancy, and both source profiles together. The fixed-L limiting opposite grade-two coefficients alone do not provide a quantitative cancellation rate. No physical score or criterion change.
