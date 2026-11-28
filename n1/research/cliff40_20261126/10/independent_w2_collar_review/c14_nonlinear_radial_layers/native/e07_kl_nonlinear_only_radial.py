from pathlib import Path
s=Path('e07_kl_intermediate_native_radial.py').read_text()
s=s.replace("s=s.replace(\"assert Rhi<0\", \"assert Dtot>0\")","""s=s.replace("assert Rhi<0", "assert Dtot>0")
s=s.replace("  F4+=w*P*pf*(gstep*Pstep+gm*(Pstep-1)+Hcap/2)", '''
  # The degree-one Schur response in E contributes ONLY s, so cancels
  # exactly from F(1)-F(0)-c1, including the raw first Pf trace.
  x=2*cmax
  tlin=4*x
  logrem=2*x*x/(1-x)
  lmax=tlin+logrem
  pfvar=lmax/(1-lmax)
  pfquad=logrem+lmax*lmax/(2*(1-lmax))
  gquad=am*bmax*4*cmax/(1-x)
  nonlinear_at_one=gm*pfquad+2*am*bmax*pfvar+gquad*Pstep
  nonlinear_c1=20*cmax*am*bmax+40*cmax*cmax*gm
  F4+=w*P*pf*(nonlinear_at_one+nonlinear_c1)
''')""")
s=s.replace("e07_kl_intermediate_native_radial_", "e07_kl_nonlinear_only_radial_")
exec(s)
