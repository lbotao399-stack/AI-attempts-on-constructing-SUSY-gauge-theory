from pathlib import Path
s=Path('ifleft74-tilt-tensor/run.cpp').read_text()
s=s.replace('constexpr int QD=4;', '#include "ifleft74-tilt-tensor/continuum.inc"\nconstexpr int QD=4, BC=13;')
s=s.replace('0<=kcase&&kcase<=2','0<=kcase&&kcase<=1')
s=s.replace('vector<array<array<S,4>,QD>> LV(n),RM(n);\n vector<array<K,NH>> em(n),xm(n);','''vector<array<array<S,4>,QD>> LV(n);
 vector<array<array<S,4>,QD>> RM[BC];
 vector<array<K,NH>> em[BC],xm[BC];
 for(int b=0;b<BC;b++){em[b].resize(n);xm[b].resize(n);RM[b].resize(n);}
 auto GWq=Gweights();''')
a=s.index('  for(int j=0;j<m;j++)for(auto p:ang[j]){'); b=s.index('\n for(int i=0;i<n;i++)for(int j=0;j<n;j++){',a)
s=s[:a]+'''  for(auto w:GWq) {
   I sign=(kcase&&w.par)?I(-1):I(1);
   K z=size(prod(A[w.l],B[w.j]),sign*w.w);
   em[w.d][i][w.h]=add(em[w.d][i][w.h],prod(z,h.we));
  }
 }'''+s[b:]
s=s.replace('for(int l=0;l<NH;l++)xm[i][l]=add(xm[i][l],prod(q[LL[l]],em[j][l]));','for(int b=0;b<BC;b++)for(int l=0;l<NH;l++)xm[b][i][l]=add(xm[b][i][l],prod(q[LL[l]],em[b][j][l]));')
s=s.replace('   K wx=prod(x.wx,xm[i][k]);','   K wx[BC];for(int b=0;b<BC;b++)wx[b]=prod(x.wx,xm[b][i][k]);')
s=s.replace('RM[j][q][o]=sum(RM[j][q][o],therm(J,wx));','for(int b=0;b<BC;b++) RM[b][j][q][o]=sum(RM[b][j][q][o],therm(J,wx[b]));')
s=s.replace(' S Z[QD]{};\n for(int q=0;q<QD;q++)for(int l=0;l<4;l++)for(int i=0;i<n;i++){\n  S h{};for(int j=0;j<n;j++)h=sum(h,therm(RM[j][q][l],prod(a[j].wy,cut[LL[l]][i*n+j])));\n  Z[q]=sum(Z[q],mult(h,LV[i][q][l]));',''' S Z[BC][QD]{};
 for(int b=0;b<BC;b++)for(int q=0;q<QD;q++)for(int l=0;l<4;l++)for(int i=0;i<n;i++){
  S h{};for(int j=0;j<n;j++)h=sum(h,therm(RM[b][j][q][l],prod(a[j].wy,cut[LL[l]][i*n+j])));
  Z[b][q]=sum(Z[b][q],mult(h,LV[i][q][l]));''')
s=s.replace('for(int q=0;q<QD;q++){\n  I p=r1*NS[q][2];','for(int b=0;b<BC;b++)for(int q=0;q<QD;q++){\n  I p=r1*NS[q][2];').replace('emit(labels[q],I(kcase),therm(mult(Z[q],unary),Bp));','emit(("bern"+to_string(b)+"-"+labels[q]).c_str(),I(kcase),therm(mult(Z[b][q],unary),Bp));')
Path('ifleft74-tilt-tensor/continuum.cpp').write_text(s)
