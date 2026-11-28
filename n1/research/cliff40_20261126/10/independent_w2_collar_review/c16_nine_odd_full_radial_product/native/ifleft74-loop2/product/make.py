from pathlib import Path
p=Path('ifleft74-loop2/product')
a=Path('ifleft74-p1radial/curve.cpp').read_text()
b=Path('ifleft74-p2bivar/run.cpp').read_text()
a=a.replace('int main(int argc,char **argv){','#include "ifleft74-loop2/product/mat.inc"\nint main(int argc,char **argv){')
a=a.replace('I up2=I(-3)/I(5),rp2=I(4)/I(5);','')
a=a.replace('vector<Modal> Right(n);','vector<array<PK,LC+1>> Right(n);')
a=a.replace('auto f2=F(I(38)+I(12)*(up2+u.u)+I(2)*(up2*u.u+rp2*u.r*t));K y=prod({f2[0],f2[1]},u.wz);','auto f2=Fparam(u.u,u.r,t);')
a=a.replace('Right[i][l]=add(Right[i][l],size(y,P[j][l]*w));','for(int d=0;d<49;d++) Right[i][l][d]=add(Right[i][l][d],size(prod(f2[d],u.wz),P[j][l]*w));')
first=a[:a.index(' array<array<S,97>,QD> Z{};')]
first += (p/'end.inc').read_text()
(p/'run.cpp').write_text(first)
